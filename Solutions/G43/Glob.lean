/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Ring

/-! # The global gadget graph: one template block per clause, link edges along each variable's ring -/

namespace G43
open OMA.S_mo_43679

/-! ## Props extracted from the template checks -/

theorem P_range {i k : ℕ} (hi : i < 176) (hk : k < 3) : tn i k ≤ 176 := by
  have h := allH_spec ck_range_ok i hi k hk
  simpa using h

theorem P_dng {i k : ℕ} (hi : i < 176) (hk : k < 3) : tn i k = 176 ↔ (dng i = true ∧ k = 2) := by
  have h := allH_spec ck_dng_ok i hi k hk
  simp only [beq_iff_eq, Bool.and_eq_true] at h
  revert h
  cases dng i <;> by_cases h1 : tn i k = 176 <;> by_cases h2 : k = 2 <;> simp [h1, h2]

theorem P_rp {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
    lrp i k < 3 ∧ tn (tn i k) (lrp i k) = i := by
  have h := allH_spec ck_rp_ok i hi k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · exact h

theorem P_inj {i k j : ℕ} (hi : i < 176) (hk : k < 3) (hj : j < 3) (h : tn i k = tn i j) : k = j := by
  have h1 := c3_spec (allH_spec ck_inj_ok i hi k hk) j hj
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h1
  tauto

theorem P_irr {i k : ℕ} (hi : i < 176) (hk : k < 3) : tn i k ≠ i := by
  have h := allH_spec ck_irr_ok i hi k hk
  simpa using h

theorem P_tf {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) {k1 k2 : ℕ} (h1 : k1 < 3) (h2 : k2 < 3) :
    tn (tn i k) k1 ≠ tn i k2 ∨ tn i k2 = 176 := by
  have h := allH_spec ck_tf_ok i hi k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · omega
  · have := c3_spec (c3_spec h k1 h1) k2 h2
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    tauto

theorem P_dd {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
    ¬ (dng i = true ∧ dng (tn i k) = true) := by
  have h := allH_spec ck_dd_ok i hi k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rcases h with h | h
  · omega
  · simp only [not_and]
    rcases h with h | h <;> simp [h]

theorem all176 {p : ℕ → Bool} (h : ((List.range 176).all p) = true) : ∀ i < 176, p i = true := by
  intro i hi
  simp only [List.all_eq_true, List.mem_range] at h
  exact h i hi

theorem P_dshape {i : ℕ} (hi : i < 176) (hd : dng i = true) :
    (i < 16 → (i - 8) / 3 < 3 ∧ i = 8 + 3 * ((i - 8) / 3)) ∧
    (¬ i < 16 → (i - 40) / 48 < 3 ∧ i = 40 + 48 * ((i - 40) / 48)) := by
  have h := all176 ck_dshape_ok i hi
  simp only [hd, Bool.not_true, Bool.false_or] at h
  split_ifs at h with h16
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨fun _ => h, fun h' => absurd h16 h'⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨fun h' => absurd h' h16, fun _ => h⟩

theorem P_dt {i k : ℕ} (hi : i < 176) (hd : dng i = true) (hk : k < 2) : tgtOK i (tn i k) = true := by
  have h := all176 ck_dt_ok i hi
  simp only [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  interval_cases k
  · exact h.1
  · exact h.2

theorem P_tfa {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) (hd : dng (tn i k) = true)
    {k2 : ℕ} (h2 : k2 < 3) : tn i k2 = 176 ∨ tgtOK (tn i k) (tn i k2) = true := by
  have h := allH_spec ck_tfa_ok i hi k hk
  simp only [Bool.or_eq_true, decide_eq_true_eq, hd, Bool.not_true] at h
  rcases h with (h | h) | h
  · omega
  · exact absurd h (by decide)
  · have := c3_spec h k2 h2
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    exact this

theorem P_tfb {i X k1 k2 : ℕ} (hi : i < 176) (hd : dng i = true) (hX : X < 176)
    (hXt : (if i < 16 then isUL X else isBv X) = true) (h1 : k1 < 2) (h2 : k2 < 2) : tn X k1 ≠ tn i k2 := by
  have h := all176 ck_tfb_ok i hi
  simp only [hd, Bool.not_true, Bool.false_or] at h
  have h' := all176 h X hX
  simp only [hXt, Bool.not_true, Bool.false_or] at h'
  have := c3_spec (c3_spec h' k1 (by omega)) k2 (by omega)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  omega

/-! ## The global graph -/

section Glob
variable (Φ : Inst)

abbrev Vx := Fin (nc Φ) × Fin 176

def f3 (x : ℕ) : Fin 3 := ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩

def lin (j : Fin (nc Φ)) (r : Fin 3) : Fin (nc Φ * 3) := finProdFinEquiv (j, r)
def unl (o : Fin (nc Φ * 3)) : Fin (nc Φ) × Fin 3 := finProdFinEquiv.symm o

theorem lin_unl (o : Fin (nc Φ * 3)) : lin Φ (unl Φ o).1 (unl Φ o).2 = o := by
  simp only [lin, unl, Prod.mk.eta, Equiv.apply_symm_apply]

theorem unl_lin (j : Fin (nc Φ)) (r : Fin 3) : unl Φ (lin Φ j r) = (j, r) := by
  simp [lin, unl]

def ULv (r : Fin 3) : Fin 176 := ⟨40 + 48 * r.val, by omega⟩
def Bv (r : Fin 3) : Fin 176 := ⟨8 + 3 * r.val, by omega⟩

def gnb (v : Vx Φ) (k : Fin 3) : Vx Φ :=
  if h : tn v.2.val k.val < 176 then (v.1, ⟨tn v.2.val k.val, h⟩)
  else if v.2.val < 16 then
    ((unl Φ (pred Φ (lin Φ v.1 (f3 ((v.2.val - 8) / 3))))).1,
      ULv (unl Φ (pred Φ (lin Φ v.1 (f3 ((v.2.val - 8) / 3))))).2)
  else
    ((unl Φ (succ Φ (lin Φ v.1 (f3 ((v.2.val - 40) / 48))))).1,
      Bv (unl Φ (succ Φ (lin Φ v.1 (f3 ((v.2.val - 40) / 48))))).2)

def grp (v : Vx Φ) (k : Fin 3) : Fin 3 := if tn v.2.val k.val < 176 then f3 (lrp v.2.val k.val) else 2

theorem dng_ULv (r : Fin 3) : dng (ULv r).val = true := by fin_cases r <;> decide
theorem dng_Bv (r : Fin 3) : dng (Bv r).val = true := by fin_cases r <;> decide
theorem tn_ULv (r : Fin 3) : tn (ULv r).val 2 = 176 := by fin_cases r <;> decide
theorem tn_Bv (r : Fin 3) : tn (Bv r).val 2 = 176 := by fin_cases r <;> decide
theorem f3_ULv (r : Fin 3) : f3 (((ULv r).val - 40) / 48) = r := by
  fin_cases r <;> decide
theorem f3_Bv (r : Fin 3) : f3 (((Bv r).val - 8) / 3) = r := by
  fin_cases r <;> decide
theorem isUL_ULv (r : Fin 3) : isUL (ULv r).val = true := by fin_cases r <;> decide
theorem isBv_Bv (r : Fin 3) : isBv (Bv r).val = true := by fin_cases r <;> decide

theorem f3_val' {k : ℕ} (hk : k < 3) : (f3 k).val = k := by simp [f3, Nat.mod_eq_of_lt hk]

theorem gnb_loc {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : tn i.val k.val < 176) :
    gnb Φ (j, i) k = (j, ⟨tn i.val k.val, ht⟩) := by simp only [gnb, ht, dif_pos]

theorem grp_loc {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : tn i.val k.val < 176) :
    grp Φ (j, i) k = f3 (lrp i.val k.val) := by simp only [grp, ht, if_pos]

theorem grp_dng {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) :
    grp Φ (j, i) k = 2 := by simp only [grp, ht, if_neg, not_false_eq_true]

theorem dng_of {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) : dng i.val = true ∧ k = 2 := by
  have hd := (P_dng i.isLt k.isLt).mp (by have := P_range i.isLt k.isLt; omega)
  exact ⟨hd.1, Fin.ext hd.2⟩

theorem gnb_B {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) (h16 : i.val < 16) :
    ∃ r : Fin 3, i = Bv r ∧
      gnb Φ (j, i) k = ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) := by
  obtain ⟨hs1, hs2⟩ := (P_dshape i.isLt (dng_of ht).1).1 h16
  refine ⟨⟨(i.val - 8) / 3, hs1⟩, Fin.ext (by simp only [Bv]; omega), ?_⟩
  have hf : f3 ((i.val - 8) / 3) = ⟨(i.val - 8) / 3, hs1⟩ := by
    ext; simp [f3, Nat.mod_eq_of_lt hs1]
  simp only [gnb, dif_neg ht, if_pos h16, hf]

theorem gnb_UL {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) (h16 : ¬ i.val < 16) :
    ∃ r : Fin 3, i = ULv r ∧
      gnb Φ (j, i) k = ((unl Φ (succ Φ (lin Φ j r))).1, Bv (unl Φ (succ Φ (lin Φ j r))).2) := by
  obtain ⟨hs1, hs2⟩ := (P_dshape i.isLt (dng_of ht).1).2 h16
  refine ⟨⟨(i.val - 40) / 48, hs1⟩, Fin.ext (by simp only [ULv]; omega), ?_⟩
  have hf : f3 ((i.val - 40) / 48) = ⟨(i.val - 40) / 48, hs1⟩ := by
    ext; simp [f3, Nat.mod_eq_of_lt hs1]
  simp only [gnb, dif_neg ht, if_neg h16, hf]

theorem tn_ULv' (r : Fin 3) : ¬ tn (ULv r).val (2 : Fin 3).val < 176 := by
  have := tn_ULv r; simp only [Fin.val_two]; omega
theorem tn_Bv' (r : Fin 3) : ¬ tn (Bv r).val (2 : Fin 3).val < 176 := by
  have := tn_Bv r; simp only [Fin.val_two]; omega
theorem ULv_ge (r : Fin 3) : ¬ (ULv r).val < 16 := by simp only [ULv]; omega
theorem Bv_lt (r : Fin 3) : (Bv r).val < 16 := by simp only [Bv]; omega

theorem gnb_nb_rp (v : Vx Φ) (k : Fin 3) : gnb Φ (gnb Φ v k) (grp Φ v k) = v := by
  obtain ⟨j, i⟩ := v
  by_cases ht : tn i.val k.val < 176
  · rw [gnb_loc Φ ht, grp_loc Φ ht]
    obtain ⟨h1, h2⟩ := P_rp i.isLt k.isLt ht
    have h3 : tn (tn i.val k.val) (f3 (lrp i.val k.val)).val < 176 := by rw [f3_val' h1, h2]; exact i.isLt
    rw [gnb_loc Φ h3]
    simp only [f3_val' h1, h2, Prod.mk.injEq, true_and]
  · rw [grp_dng Φ ht]
    by_cases h16 : i.val < 16
    · obtain ⟨r, rfl, hg⟩ := gnb_B Φ (j := j) ht h16
      rw [hg]
      obtain ⟨r', hr', hg'⟩ := gnb_UL Φ (j := (unl Φ (pred Φ (lin Φ j r))).1) (tn_ULv' _) (ULv_ge _)
      rw [hg']
      have : r' = (unl Φ (pred Φ (lin Φ j r))).2 := by
        have := congrArg Fin.val hr'; simp only [ULv] at this; exact Fin.ext (by omega)
      subst this
      rw [lin_unl, succ_pred, unl_lin]
    · obtain ⟨r, rfl, hg⟩ := gnb_UL Φ (j := j) ht h16
      rw [hg]
      obtain ⟨r', hr', hg'⟩ := gnb_B Φ (j := (unl Φ (succ Φ (lin Φ j r))).1) (tn_Bv' _) (Bv_lt _)
      rw [hg']
      have : r' = (unl Φ (succ Φ (lin Φ j r))).2 := by
        have := congrArg Fin.val hr'; simp only [Bv] at this; exact Fin.ext (by omega)
      subst this
      rw [lin_unl, pred_succ, unl_lin]

/-- Where a dangling port leads: a vertex of the other dangling type. -/
theorem gnb_dtype {j : Fin (nc Φ)} {i : Fin 176} {k : Fin 3} (ht : ¬ tn i.val k.val < 176) :
    (if i.val < 16 then isUL (gnb Φ (j, i) k).2.val else isBv (gnb Φ (j, i) k).2.val) = true ∧
    dng (gnb Φ (j, i) k).2.val = true := by
  by_cases h16 : i.val < 16
  · obtain ⟨r, -, hg⟩ := gnb_B Φ (j := j) ht h16
    rw [hg, if_pos h16]
    exact ⟨isUL_ULv _, dng_ULv _⟩
  · obtain ⟨r, -, hg⟩ := gnb_UL Φ (j := j) ht h16
    rw [hg, if_neg h16]
    exact ⟨isBv_Bv _, dng_Bv _⟩

theorem not_tgtOK {i t : ℕ} (h : (if i < 16 then isUL t else isBv t) = true) : tgtOK i t = false := by
  unfold tgtOK; split_ifs at h ⊢ <;> simp [h]

theorem k_lt_two {i : Fin 176} {k : Fin 3} (hd : dng i.val = true) (ht : tn i.val k.val < 176) : k.val < 2 := by
  have := (P_dng i.isLt k.isLt).not.mp (by omega)
  have hk := k.isLt
  by_contra hc
  exact this ⟨hd, by omega⟩

theorem gnb_inj (v : Vx Φ) : Function.Injective (gnb Φ v) := by
  obtain ⟨j, i⟩ := v
  intro k k' h
  by_cases ht : tn i.val k.val < 176 <;> by_cases ht' : tn i.val k'.val < 176
  · rw [gnb_loc Φ ht, gnb_loc Φ ht'] at h
    simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    exact Fin.ext (P_inj i.isLt k.isLt k'.isLt h)
  · exfalso
    have hd := dng_of ht'
    have h2 := gnb_dtype Φ (j := j) ht'
    rw [← h, gnb_loc Φ ht] at h2
    have := P_dt i.isLt hd.1 (k_lt_two hd.1 ht)
    rw [not_tgtOK h2.1] at this
    exact absurd this (by decide)
  · exfalso
    have hd := dng_of ht
    have h2 := gnb_dtype Φ (j := j) ht
    rw [h, gnb_loc Φ ht'] at h2
    have := P_dt i.isLt hd.1 (k_lt_two hd.1 ht')
    rw [not_tgtOK h2.1] at this
    exact absurd this (by decide)
  · rw [(dng_of ht).2, (dng_of ht').2]

theorem gnb_irr (v : Vx Φ) (k : Fin 3) : gnb Φ v k ≠ v := by
  obtain ⟨j, i⟩ := v
  intro h
  by_cases ht : tn i.val k.val < 176
  · rw [gnb_loc Φ ht] at h
    simp only [Prod.mk.injEq, true_and] at h
    exact P_irr i.isLt k.isLt (congrArg Fin.val h)
  · have h2 := (gnb_dtype Φ (j := j) ht).1
    rw [h] at h2
    have hd := (dng_of ht).1
    simp only at h2
    split_ifs at h2 with h16 <;> simp [isUL, isBv, dng] at h2 hd <;> omega

theorem gnb_tf (v : Vx Φ) (k k1 k2 : Fin 3) : gnb Φ (gnb Φ v k) k1 ≠ gnb Φ v k2 := by
  obtain ⟨j, i⟩ := v
  by_cases ht : tn i.val k.val < 176
  · rw [gnb_loc Φ ht]
    set t : Fin 176 := ⟨tn i.val k.val, ht⟩ with htdef
    by_cases ht1 : tn t.val k1.val < 176 <;> by_cases ht2 : tn i.val k2.val < 176
    · rw [gnb_loc Φ ht1, gnb_loc Φ ht2]
      intro h
      simp only [Prod.mk.injEq, Fin.mk.injEq, true_and] at h
      rcases P_tf i.isLt k.isLt ht k1.isLt k2.isLt with h' | h'
      · exact h' h
      · omega
    · rw [gnb_loc Φ ht1]
      intro h
      have h2 := (gnb_dtype Φ (j := j) ht2).1
      rw [← h] at h2
      have hd := (dng_of ht2).1
      obtain ⟨hl3, hl2⟩ := P_rp i.isLt k.isLt ht
      rcases P_tfa (i := tn i.val k.val) (k := lrp i.val k.val) t.isLt hl3 (by rw [hl2]; exact i.isLt)
        (by rw [hl2]; exact hd) k1.isLt with h' | h'
      · exact absurd h' (ne_of_lt ht1)
      · rw [hl2] at h'
        rw [not_tgtOK h2] at h'
        exact absurd h' (by decide)
    · rw [gnb_loc Φ ht2]
      intro h
      have h2 := (gnb_dtype Φ (j := j) ht1).1
      rw [h] at h2
      have hd := (dng_of ht1).1
      rcases P_tfa i.isLt k.isLt ht hd k2.isLt with h' | h'
      · omega
      · rw [not_tgtOK h2] at h'
        exact absurd h' (by decide)
    · exact absurd ⟨(dng_of ht2).1, (dng_of ht1).1⟩ (P_dd i.isLt k.isLt ht)
  · have hd := dng_of ht
    have hk := hd.2
    by_cases hk1 : k1 = 2
    · subst hk1
      have := gnb_nb_rp Φ (j, i) k
      rw [grp_dng Φ ht] at this
      rw [this]
      exact fun h => gnb_irr Φ (j, i) k2 h.symm
    · have hX := gnb_dtype Φ (j := j) ht
      set w := gnb Φ (j, i) k with hw
      have hwl : tn w.2.val k1.val < 176 := by
        by_contra hc
        exact hk1 (dng_of hc).2
      rw [gnb_loc Φ hwl]
      by_cases hk2 : k2 = k
      · subst hk2
        intro h
        have := congrArg Prod.snd h
        simp only at this
        exact P_irr w.2.isLt k1.isLt (congrArg Fin.val this)
      · have ht2 : tn i.val k2.val < 176 := by
          by_contra hc
          exact hk2 (by rw [(dng_of hc).2, hk])
        rw [gnb_loc Φ ht2]
        intro h
        have := congrArg (fun p => p.2.val) h
        simp only at this
        exact P_tfb i.isLt hd.1 w.2.isLt hX.1 (k_lt_two hX.2 hwl) (k_lt_two hd.1 ht2) this

def graph : PG (Vx Φ) where
  nb := gnb Φ
  rp := grp Φ
  nb_rp := gnb_nb_rp Φ
  inj := gnb_inj Φ
  irr := gnb_irr Φ
  tf := gnb_tf Φ

def eqv : Vx Φ ≃ Fin (nc Φ * 176) := finProdFinEquiv

/-- The reduction's output: the edge set of the gadget graph on `Fin (176 · #clauses)`. -/
def gEdges : Finset (Edge (nc Φ * 176)) := (graph Φ).edges (eqv Φ)

end Glob
end G43
