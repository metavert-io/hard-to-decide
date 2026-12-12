/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Back

/-! # The reduction: monotone NAE-3SAT instance ↦ (gadget graph, `2N`) -/

namespace G43
open OMA.S_mo_43679

theorem mem_pats (s0 s1 s2 : Bool) : (s0, s1, s2) ∈ pats := by
  cases s0 <;> cases s1 <;> cases s2 <;> decide

theorem P_lcons (s0 s1 s2 : Bool) {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
    lab s0 s1 s2 (tn i k) (lrp i k) = (lab s0 s1 s2 i k).flip := by
  have h := ck_lcons_ok
  simp only [ck_lcons, List.all_eq_true] at h
  have h' := allH_spec (h _ (mem_pats s0 s1 s2)) i hi k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h' | h'
  · omega
  · exact h'

theorem P_lok (s0 s1 s2 : Bool) (hn : ¬ (s0 = s1 ∧ s1 = s2)) {i : ℕ} (hi : i < 176) :
    okv (lab s0 s1 s2 i 0) (lab s0 s1 s2 i 1) (lab s0 s1 s2 i 2) := by
  have h := ck_lok_ok
  simp only [ck_lok, List.all_eq_true] at h
  have h' := h _ (mem_pats s0 s1 s2)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h'
  rcases h' with h' | h'
  · exact absurd h' hn
  · exact h' i hi

theorem P_ldng (s0 s1 s2 : Bool) (r : ℕ) (hr : r < 3) :
    lab s0 s1 s2 (8 + 3 * r) 2 = src (sr s0 s1 s2 r) ∧ lab s0 s1 s2 (40 + 48 * r) 2 = bd (sr s0 s1 s2 r) := by
  have h := ck_ldng_ok
  simp only [ck_ldng, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h _ (mem_pats s0 s1 s2) r hr

theorem flip_src (b : Bool) : (src b).flip = bd b := by cases b <;> rfl
theorem flip_bd (b : Bool) : (bd b).flip = src b := by cases b <;> rfl

section Fwd
variable (Φ : Inst)

/-- The labelling given by an assignment. -/
def gl (τ : Fin Φ.numVars → Bool) (v : Vx Φ) (k : Fin 3) : Lab :=
  lab (τ (var Φ (lin Φ v.1 0))) (τ (var Φ (lin Φ v.1 1))) (τ (var Φ (lin Φ v.1 2))) v.2.val k.val

theorem sr_lin (τ : Fin Φ.numVars → Bool) (j : Fin (nc Φ)) (r : Fin 3) :
    sr (τ (var Φ (lin Φ j 0))) (τ (var Φ (lin Φ j 1))) (τ (var Φ (lin Φ j 2))) r.val = τ (var Φ (lin Φ j r)) := by
  fin_cases r <;> rfl

/-- A not-all-equal assignment `τ` gives the good labelling `gl Φ τ` of the gadget graph. -/
theorem forward (τ : Fin Φ.numVars → Bool) (hτ : ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)) :
    (graph Φ).Good (gl Φ τ) := by
  constructor
  · rintro ⟨j, i⟩ k
    change gl Φ τ (gnb Φ (j, i) k) (grp Φ (j, i) k) = (gl Φ τ (j, i) k).flip
    by_cases ht : tn i.val k.val < 176
    · have hg : gnb Φ (j, i) k = (j, ⟨tn i.val k.val, ht⟩) := by simp only [gnb, ht, dif_pos]
      have hr : grp Φ (j, i) k = f3 (lrp i.val k.val) := by simp only [grp, ht, if_pos]
      rw [hg, hr]
      simp only [gl]
      rw [f3_val (P_rp i.isLt k.isLt ht).1]
      exact P_lcons _ _ _ i.isLt k.isLt ht
    · have hd := (P_dng i.isLt k.isLt).mp (by have := P_range i.isLt k.isLt; omega)
      have hk2 : k = 2 := Fin.ext hd.2
      subst hk2
      have hr : grp Φ (j, i) 2 = 2 := by simp only [grp, ht, if_neg, not_false_eq_true]
      rw [hr]
      have hs := P_dshape i.isLt hd.1
      by_cases h16 : i.val < 16
      · obtain ⟨hs1, hs2⟩ := hs.1 h16
        set r : Fin 3 := ⟨(i.val - 8) / 3, hs1⟩ with hrdef
        have hf : f3 ((i.val - 8) / 3) = r := by ext; simp [f3, hrdef, Nat.mod_eq_of_lt hs1]
        have hg : gnb Φ (j, i) 2 = ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) := by
          simp only [gnb, dif_neg ht, if_pos h16, hf]
        rw [hg]
        simp only [gl, Fin.val_two]
        have e1 := (P_ldng (τ (var Φ (lin Φ (unl Φ (pred Φ (lin Φ j r))).1 0)))
          (τ (var Φ (lin Φ (unl Φ (pred Φ (lin Φ j r))).1 1)))
          (τ (var Φ (lin Φ (unl Φ (pred Φ (lin Φ j r))).1 2))) _ (unl Φ (pred Φ (lin Φ j r))).2.isLt).2
        have e2 := (P_ldng (τ (var Φ (lin Φ j 0))) (τ (var Φ (lin Φ j 1))) (τ (var Φ (lin Φ j 2))) _ hs1).1
        rw [show (ULv (unl Φ (pred Φ (lin Φ j r))).2).val = 40 + 48 * (unl Φ (pred Φ (lin Φ j r))).2.val from rfl,
          e1, sr_lin, lin_unl, var_pred]
        rw [← hs2] at e2
        rw [e2, flip_src]
        congr 1
        exact (sr_lin Φ τ j r).symm
      · obtain ⟨hs1, hs2⟩ := hs.2 h16
        set r : Fin 3 := ⟨(i.val - 40) / 48, hs1⟩ with hrdef
        have hf : f3 ((i.val - 40) / 48) = r := by ext; simp [f3, hrdef, Nat.mod_eq_of_lt hs1]
        have hg : gnb Φ (j, i) 2 = ((unl Φ (succ Φ (lin Φ j r))).1, Bv (unl Φ (succ Φ (lin Φ j r))).2) := by
          simp only [gnb, dif_neg ht, if_neg h16, hf]
        rw [hg]
        simp only [gl, Fin.val_two]
        have e1 := (P_ldng (τ (var Φ (lin Φ (unl Φ (succ Φ (lin Φ j r))).1 0)))
          (τ (var Φ (lin Φ (unl Φ (succ Φ (lin Φ j r))).1 1)))
          (τ (var Φ (lin Φ (unl Φ (succ Φ (lin Φ j r))).1 2))) _ (unl Φ (succ Φ (lin Φ j r))).2.isLt).1
        have e2 := (P_ldng (τ (var Φ (lin Φ j 0))) (τ (var Φ (lin Φ j 1))) (τ (var Φ (lin Φ j 2))) _ hs1).2
        rw [show (Bv (unl Φ (succ Φ (lin Φ j r))).2).val = 8 + 3 * (unl Φ (succ Φ (lin Φ j r))).2.val from rfl,
          e1, sr_lin, lin_unl, var_succ]
        rw [← hs2] at e2
        rw [e2, flip_bd]
        congr 1
        exact (sr_lin Φ τ j r).symm
  · rintro ⟨j, i⟩
    obtain ⟨v0, v1, v2⟩ := var_lin (Φ := Φ) j
    have hn := hτ _ (List.get_mem Φ.clauses j)
    rw [← v0, ← v1, ← v2] at hn
    exact P_lok _ _ _ hn i.isLt

end Fwd

/-- The core of the reduction: the gadget graph is cubic, and it has an edge partition into triples of total order at most
`2N` iff the instance is not-all-equal satisfiable. -/
theorem reduction_correct (Φ : Inst) :
    cubic (gEdges Φ) ∧ (admitsPartition (gEdges Φ) (2 * (nc Φ * 176)) ↔ Φ.Feasible) := by
  refine ⟨PG.cubic_edges _ _, fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, hl⟩ := PG.good_of_part _ _ h
    exact backward hl
  · obtain ⟨τ, hτ⟩ := h
    exact PG.part_of_good _ _ _ (forward Φ τ hτ)

end G43
