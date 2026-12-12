/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.MonotoneNAE
import Gadgets.Helpers
import TM2Core.ThreeSAT

/-! The 3-SAT to monotone NAE map on PaperLib instances, its occurrence data, and their polynomial-time computation. -/
/-! # The reduction's output as explicit functions of the 3-SAT instance (for the machine) -/

namespace Gadgets
open Computability Turing

/-- PaperLib's 3-SAT instance as our `S3` (same fields). -/
def toS3 (F : ThreeSATInstance) : S3 := ⟨F.numVars, F.clauses⟩

/-- Vertex of a literal in the monotone instance: `P x = x`, `N x = n + x`. -/
def lv (F : ThreeSATInstance) (p : Bool) (v : ℕ) : ℕ := if p then v else F.numVars + v

/-- The variable of occurrence `o` (role `o % 3` of clause `o / 3`) of `toM (toS3 F)`. -/
def varN (F : ThreeSATInstance) (o : ℕ) : ℕ :=
  if decide (o / 3 < F.numVars) then
    (if decide (o % 3 = 0) then o / 3 else F.numVars + o / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 0) then
    (if decide (o % 3 = 0) then
      lv F (clauseLit1Pol F ((o / 3 - F.numVars) / 3)) (clauseLit1Var F ((o / 3 - F.numVars) / 3))
     else if decide (o % 3 = 1) then
      lv F (clauseLit2Pol F ((o / 3 - F.numVars) / 3)) (clauseLit2Var F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + (o / 3 - F.numVars) / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 1) then
    (if decide (o % 3 = 0) then 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3
     else if decide (o % 3 = 1) then
      lv F (clauseLit3Pol F ((o / 3 - F.numVars) / 3)) (clauseLit3Var F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + 2 * F.clauses.length)
  else
    (if decide (o % 3 = 0) then 2 * F.numVars + (o / 3 - F.numVars) / 3
     else 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3)

/-- Number of occurrences of `toM (toS3 F)`. -/
def nO (F : ThreeSATInstance) : ℕ := 3 * (F.numVars + 3 * F.clauses.length)

/-- `s` is the next occurrence of the same variable after `o`, cyclically. -/
def sucR (F : ThreeSATInstance) (o s : ℕ) : Bool :=
  decide (varN F s = varN F o) &&
  ((decide (o < s) && (List.range (nO F)).all (fun p =>
      !(decide (o < p) && decide (p < s) && decide (varN F p = varN F o)))) ||
   (decide (s ≤ o) && (List.range (nO F)).all (fun p =>
      !((decide (o < p) || decide (p < s)) && decide (varN F p = varN F o)))))

end Gadgets


namespace Gadgets
open Computability Turing

theorem toS3_sat (F : ThreeSATInstance) : F.IsSatisfiable ↔ (toS3 F).Sat := Iff.rfl

theorem nc_toM (G : S3) : nc (toM G) = G.numVars + 3 * G.clauses.length := by
  have h3 : ∀ j, (cl3 G j).length = 3 := fun j => rfl
  simp only [nc, toM, List.length_append, List.length_map, List.length_finRange, List.length_flatMap, h3,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem getElem?_flatMap3 {β γ : Type} (f : β → List γ) (hf : ∀ b, (f b).length = 3) :
    ∀ (L : List β) (d : ℕ), (L.flatMap f)[d]? = (L[d / 3]?).bind (fun b => (f b)[d % 3]?)
  | [], d => by simp
  | b :: L, d => by
    rw [List.flatMap_cons]
    by_cases hd : d < 3
    · rw [List.getElem?_append_left (by rw [hf]; exact hd)]
      have h1 : d / 3 = 0 := by omega
      have h2 : d % 3 = d := by omega
      simp [h1, h2]
    · rw [List.getElem?_append_right (by rw [hf]; omega), hf, getElem?_flatMap3 f hf L (d - 3)]
      have h1 : d / 3 = (d - 3) / 3 + 1 := by omega
      have h2 : d % 3 = (d - 3) % 3 := by omega
      rw [h1, h2, List.getElem?_cons_succ]

section V
variable (F : ThreeSATInstance)

theorem vL_val (l : Fin (toS3 F).numVars × Bool) : (vL (toS3 F) l).val = lv F l.2 l.1.val := by
  unfold vL lv; split <;> rfl

theorem toM_get (G : S3) (c : ℕ) : (toM G).clauses[c]? =
    ((List.finRange G.numVars).map (fun x => (mP G x, vN G x, vN G x)) ++
      (List.finRange G.clauses.length).flatMap (cl3 G))[c]? := rfl

theorem cl_vals (c : ℕ) (hc : c < (toM (toS3 F)).clauses.length) :
    ((toM (toS3 F)).clauses[c].1.val = varN F (3 * c) ∧ (toM (toS3 F)).clauses[c].2.1.val = varN F (3 * c + 1) ∧
      (toM (toS3 F)).clauses[c].2.2.val = varN F (3 * c + 2)) := by
  have e0 : 3 * c / 3 = c := by omega
  have e1 : (3 * c + 1) / 3 = c := by omega
  have e2 : (3 * c + 2) / 3 = c := by omega
  have f0 : 3 * c % 3 = 0 := by omega
  have f1 : (3 * c + 1) % 3 = 1 := by omega
  have f2 : (3 * c + 2) % 3 = 2 := by omega
  simp only [varN, e0, e1, e2, f0, f1, f2]
  have hlen : (toM (toS3 F)).clauses.length = F.numVars + 3 * F.clauses.length := nc_toM (toS3 F)
  by_cases hcn : c < F.numVars
  · have hT : (toM (toS3 F)).clauses[c]? =
        some (mP (toS3 F) ⟨c, hcn⟩, vN (toS3 F) ⟨c, hcn⟩, vN (toS3 F) ⟨c, hcn⟩) := by
      rw [toM_get, List.getElem?_append_left]
      · rw [List.getElem?_eq_getElem (by simpa [toS3] using hcn)]
        simp [toS3] <;> rfl
      · simpa [toS3] using hcn
    obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp hT
    simp only [hT']
    simp [mP, vN, hcn, toS3]
  · have hj : (c - F.numVars) / 3 < F.clauses.length := by omega
    have hB : (toM (toS3 F)).clauses[c]? =
        (cl3 (toS3 F) ⟨(c - F.numVars) / 3, hj⟩)[(c - F.numVars) % 3]? := by
      rw [toM_get, List.getElem?_append_right]
      · simp only [List.length_map, List.length_finRange]
        rw [getElem?_flatMap3 _ (fun _ => rfl), List.getElem?_eq_getElem (by simpa [toS3] using hj)]
        simp [toS3] <;> rfl
      · simp [toS3]; omega
    have g1 := clauseLit1Var_of_lt (Φ := F) hj
    have g2 := clauseLit2Var_of_lt (Φ := F) hj
    have g3 := clauseLit3Var_of_lt (Φ := F) hj
    have p1 := clauseLit1Pol_of_lt (Φ := F) hj
    have p2 := clauseLit2Pol_of_lt (Φ := F) hj
    have p3 := clauseLit3Pol_of_lt (Φ := F) hj
    let jj : Fin (toS3 F).clauses.length := ⟨(c - F.numVars) / 3, hj⟩
    rcases (by omega : (c - F.numVars) % 3 = 0 ∨ (c - F.numVars) % 3 = 1 ∨ (c - F.numVars) % 3 = 2)
      with hs | hs | hs
    · rw [hs] at hB
      have hc3 : (cl3 (toS3 F) jj)[0]? = some (vL (toS3 F) ((toS3 F).clauses.get jj).1,
          vL (toS3 F) ((toS3 F).clauses.get jj).2.1, vY (toS3 F) jj) := by simp [cl3]
      obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
      simp only [hT', vL_val]
      simp [vY, hcn, hs, g1, g2, p1, p2, toS3, jj]
    · rw [hs] at hB
      have hc3 : (cl3 (toS3 F) jj)[1]? = some (vY' (toS3 F) jj,
          vL (toS3 F) ((toS3 F).clauses.get jj).2.2, vZ (toS3 F)) := by simp [cl3]
      obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
      simp only [hT', vL_val]
      simp [vY', vZ, hcn, hs, g3, p3, toS3, jj]
    · rw [hs] at hB
      have hc3 : (cl3 (toS3 F) jj)[2]? = some (vY (toS3 F) jj, vY' (toS3 F) jj, vY' (toS3 F) jj) := by
        simp [cl3]
      obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
      simp only [hT']
      simp [vY, vY', hcn, hs, toS3, jj]

theorem var_val (o : ℕ) (ho : o < nc (toM (toS3 F)) * 3) :
    (var (toM (toS3 F)) ⟨o, ho⟩).val = varN F o := by
  obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 3 ∧ o = 3 * c + r := ⟨o / 3, o % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hc : c < (toM (toS3 F)).clauses.length := by unfold nc at ho; omega
  obtain ⟨h0, h1, h2⟩ := cl_vals F c hc
  have hd : (3 * c + r) / 3 = c := by omega
  have hm : (3 * c + r) % 3 = r := by omega
  unfold var
  simp only [finProdFinEquiv_symm_apply, List.get_eq_getElem, Fin.coe_divNat, hd]
  have hmod : (Fin.modNat (⟨3 * c + r, ho⟩ : Fin (nc (toM (toS3 F)) * 3))) = ⟨r, hr⟩ := by
    ext; simp only [Fin.coe_modNat]; omega
  rw [hmod]
  interval_cases r
  · simpa using h0
  · simpa using h1
  · simpa using h2

end V

/-- The ring successor, characterized without minima. -/
theorem succ_char (Φ : Inst) (o s : Fin (nc Φ * 3)) :
    succ Φ o = s ↔ (var Φ s = var Φ o ∧
      ((o < s ∧ ∀ p, o < p → p < s → var Φ p ≠ var Φ o) ∨
       (s ≤ o ∧ (∀ p, o < p → var Φ p ≠ var Φ o) ∧ ∀ p, p < s → var Φ p ≠ var Φ o))) := by
  have hocc : o ∈ occ Φ (var Φ o) := mem_occ Φ o
  have hne : (occ Φ (var Φ o)).Nonempty := ⟨o, hocc⟩
  unfold succ succx
  by_cases h : (aft Φ (var Φ o) o).Nonempty
  · rw [dif_pos h]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (aft Φ (var Φ o) o) h)
    constructor
    · rintro rfl
      refine ⟨hm.2.2, Or.inl ⟨hm.2.1, fun p hp1 hp2 hp3 => ?_⟩⟩
      have := Finset.min'_le (aft Φ (var Φ o) o) p (by simp [aft, hp1, hp3])
      exact absurd (lt_of_lt_of_le hp2 this) (lt_irrefl _)
    · rintro ⟨hv, ⟨hos, hmin⟩ | ⟨-, hno, -⟩⟩
      · apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [aft, hos, hv])
        · by_contra hlt
          push Not at hlt
          exact hmin _ hm.2.1 hlt hm.2.2
      · obtain ⟨p, hp⟩ := h
        simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact absurd hp.2 (hno p hp.1)
  · rw [dif_neg h, dif_pos hne]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (occ Φ (var Φ o)) hne)
    have hno : ∀ p, o < p → var Φ p ≠ var Φ o := fun p hp hv => h ⟨p, by simp [aft, hp, hv]⟩
    constructor
    · rintro rfl
      refine ⟨hm.2, Or.inr ⟨Finset.min'_le _ _ hocc, hno, fun p hp hv => ?_⟩⟩
      have := Finset.min'_le (occ Φ (var Φ o)) p (by simp [occ, hv])
      exact absurd (lt_of_lt_of_le hp this) (lt_irrefl _)
    · rintro ⟨hv, ⟨hos, -⟩ | ⟨-, -, hbef⟩⟩
      · exact absurd hv (hno s hos)
      · apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [occ, hv])
        · by_contra hlt
          push Not at hlt
          exact hbef _ hlt hm.2

theorem nb3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (!(decide a && decide b && decide c)) = true ↔ ¬ (a ∧ b ∧ c) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

theorem nb3' (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    (!((decide a || decide b) && decide c)) = true ↔ ¬ ((a ∨ b) ∧ c) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

theorem nO_eq (F : ThreeSATInstance) : nO F = nc (toM (toS3 F)) * 3 := by
  rw [nc_toM]; unfold nO; simp only [toS3]; ring

/-- `sucR F o s` holds exactly when `s` is the next occurrence of the variable of `o` in
`toM (toS3 F)` (cyclically), so the explicit description agrees with `succ`. -/
theorem sucR_iff (F : ThreeSATInstance) (o s : ℕ) (ho : o < nc (toM (toS3 F)) * 3)
    (hs : s < nc (toM (toS3 F)) * 3) :
    sucR F o s = true ↔ (succ (toM (toS3 F)) ⟨o, ho⟩).val = s := by
  have hv : ∀ p (hp : p < nc (toM (toS3 F)) * 3), (var (toM (toS3 F)) ⟨p, hp⟩).val = varN F p := var_val F
  have key : (succ (toM (toS3 F)) ⟨o, ho⟩).val = s ↔ succ (toM (toS3 F)) ⟨o, ho⟩ = ⟨s, hs⟩ := by
    rw [Fin.ext_iff]
  rw [key, succ_char]
  simp only [sucR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    nb3, nb3', nO_eq]
  have hvv : ∀ (p : Fin (nc (toM (toS3 F)) * 3)), (var (toM (toS3 F)) p = var (toM (toS3 F)) ⟨o, ho⟩ ↔
      varN F p.val = varN F o) := by
    intro p
    rw [Fin.ext_iff, hv p.val p.isLt, hv o ho]
  rw [hvv ⟨s, hs⟩]
  simp only [Fin.mk_lt_mk, Fin.mk_le_mk]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · refine ⟨h1, Or.inl ⟨h2, fun p hp1 hp2 hp3 => ?_⟩⟩
      exact h3 p.val p.isLt ⟨hp1, hp2, (hvv p).mp hp3⟩
    · refine ⟨h1, Or.inr ⟨h2, fun p hp1 hp3 => ?_, fun p hp1 hp3 => ?_⟩⟩
      · exact h3 p.val p.isLt ⟨Or.inl hp1, (hvv p).mp hp3⟩
      · exact h3 p.val p.isLt ⟨Or.inr hp1, (hvv p).mp hp3⟩
  · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3, h4⟩⟩
    · refine ⟨h1, Or.inl ⟨h2, fun p hp ⟨hp1, hp2, hp3⟩ => ?_⟩⟩
      exact h3 ⟨p, hp⟩ hp1 hp2 ((hvv ⟨p, hp⟩).mpr hp3)
    · refine ⟨h1, Or.inr ⟨h2, fun p hp ⟨hp1, hp3⟩ => ?_⟩⟩
      rcases hp1 with hp1 | hp1
      · exact h3 ⟨p, hp⟩ hp1 ((hvv ⟨p, hp⟩).mpr hp3)
      · exact h4 ⟨p, hp⟩ hp1 ((hvv ⟨p, hp⟩).mpr hp3)

end Gadgets


namespace Gadgets
open Computability Turing

section M
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → ThreeSATInstance}

theorem cnv (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => (F x).numVars) :=
  hF.comp computableInPolyTime_numVars_threeSAT

theorem cnm (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => (F x).clauses.length) :=
  hF.comp computableInPolyTime_numClauses_threeSAT

theorem clv {p : α → Bool} {v : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (hp : ComputableInPolyTime ea encodeBool p) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea unaryUnit (fun x => lv (F x) (p x) (v x)) :=
  (ComputableInPolyTime.ite hp hv (qadd (cnv hF) hv)).of_eq fun _ => rfl

section Lits
variable {j : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F) (hj : ComputableInPolyTime ea unaryUnit j)
include hF hj

theorem c1v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit1Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit1Var
theorem c2v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit2Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit2Var
theorem c3v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit3Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit3Var
theorem c1p : ComputableInPolyTime ea encodeBool (fun x => clauseLit1Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit1Pol
theorem c2p : ComputableInPolyTime ea encodeBool (fun x => clauseLit2Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit2Pol
theorem c3p : ComputableInPolyTime ea encodeBool (fun x => clauseLit3Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit3Pol

end Lits

/-- `varN` (the variable of an occurrence) is computable in polynomial time from the encoded instance. -/
theorem cvarN {o : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (ho : ComputableInPolyTime ea unaryUnit o) :
    ComputableInPolyTime ea unaryUnit (fun x => varN (F x) (o x)) := by
  have hn := cnv hF
  have hm := cnm hF
  have hc := qdiv ho (qconst 3)
  have hr := qmod ho (qconst 3)
  have hd := qsub hc hn
  have hj := qdiv hd (qconst 3)
  have hs := qmod hd (qconst 3)
  have h2n := qmul (qconst 2) hn
  exact (ComputableInPolyTime.ite (qlt hc hn) (ComputableInPolyTime.ite (qeq hr (qconst 0)) hc (qadd hn hc))
    (ComputableInPolyTime.ite (qeq hs (qconst 0))
      (ComputableInPolyTime.ite (qeq hr (qconst 0)) (clv hF (c1p hF hj) (c1v hF hj))
        (ComputableInPolyTime.ite (qeq hr (qconst 1)) (clv hF (c2p hF hj) (c2v hF hj)) (qadd h2n hj)))
      (ComputableInPolyTime.ite (qeq hs (qconst 1))
        (ComputableInPolyTime.ite (qeq hr (qconst 0)) (qadd (qadd h2n hm) hj)
          (ComputableInPolyTime.ite (qeq hr (qconst 1)) (clv hF (c3p hF hj) (c3v hF hj))
            (qadd h2n (qmul (qconst 2) hm))))
        (ComputableInPolyTime.ite (qeq hr (qconst 0)) (qadd h2n hj) (qadd (qadd h2n hm) hj))))).of_eq
    fun _ => rfl

/-- `nO` (the number of occurrences) is computable in polynomial time from the encoded instance. -/
theorem cnO (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => nO (F x)) :=
  qmul (qconst 3) (qadd (cnv hF) (qmul (qconst 3) (cnm hF)))

/-- `sucR` (the ring successor test) is computable in polynomial time from the encoded instance. -/
theorem csucR {o s : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (ho : ComputableInPolyTime ea unaryUnit o) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool (fun x => sucR (F x) (o x) (s x)) := by
  have hF1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeThreeSAT (fun q : α × ℕ => F q.1) :=
    qfst.comp hF
  have ho1 : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q : α × ℕ => o q.1) :=
    qfst.comp ho
  have hs1 : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q : α × ℕ => s q.1) :=
    qfst.comp hs
  have hp : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q : α × ℕ => q.2) := qsnd
  have hvo1 := cvarN hF1 ho1
  have hvp := cvarN hF1 hp
  have b1 := (((qlt ho1 hp).and (qlt hp hs1)).and (qeq hvp hvo1)).not
  have b2 := (((qlt ho1 hp).or (qlt hp hs1)).and (qeq hvp hvo1)).not
  exact ((qeq (cvarN hF hs) (cvarN hF ho)).and (((qlt ho hs).and ((cnO hF).forall_lt b1)).or
    ((qle hs ho).and ((cnO hF).forall_lt b2)))).of_eq fun _ => rfl

end M

end Gadgets
