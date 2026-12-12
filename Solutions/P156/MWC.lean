/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.MW
import P156.BJW

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.encodeWire from OMAReductions.R_mo_156324_R1

/-! # Step H2: the explicit bits are the wire table of `toM (toS3 F)` -/

namespace P156
open Computability

section C
variable (F : ThreeSATInstance)

theorem kk_eq : kk (toM (toS3 F)) = kF F := rfl

theorem nc_eq : nc (toM (toS3 F)) = F.numVars + 3 * F.clauses.length := nc_toM _

theorem NN_eq : NN (toM (toS3 F)) = NF F := by
  unfold NN NF
  rw [kk_eq, nc_eq]

/-- Port index of out-port `c` of vertex `y`. -/
def pidx (y : Vx (toM (toS3 F))) (c : Bool) : ℕ := 2 * (vnum (toM (toS3 F)) y).val + c.toNat

theorem occ_val (o : Fin (nc (toM (toS3 F)) * 3)) :
    o.val = 3 * (occJ (toM (toS3 F)) o).val + (occR (toM (toS3 F)) o).val := by
  have h1 : (occJ (toM (toS3 F)) o).val = o.val / 3 := by simp [occJ]
  have h2 : (occR (toM (toS3 F)) o).val = o.val % 3 := by simp [occR]
  omega

theorem vnum_entry (o : Fin (nc (toM (toS3 F)) * 3)) :
    (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = 2 * kF F + 18 * (o.val / 3) + o.val % 3 := by
  have h1 : (occJ (toM (toS3 F)) o).val = o.val / 3 := by simp [occJ]
  have h2 : (occR (toM (toS3 F)) o).val = o.val % 3 := by simp [occR]
  unfold entry
  rw [vnum_g, h1, h2, kk_eq]
  simp
  ring

theorem ent_entry (o : Fin (nc (toM (toS3 F)) * 3)) :
    ENT (kF F) (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = true ∧
      occA (kF F) (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = o.val := by
  rw [vnum_entry]
  unfold ENT occA
  constructor
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · omega

theorem entry_of_ent {a : ℕ} (ha : a < NF F) (he : ENT (kF F) a = true) :
    ∃ o : Fin (nc (toM (toS3 F)) * 3), o.val = occA (kF F) a ∧
      (vnum (toM (toS3 F)) (entry (toM (toS3 F)) o)).val = a := by
  unfold ENT at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hN : NF F = kF F + (kF F + (F.numVars + 3 * F.clauses.length) * 18) := rfl
  have hlt : occA (kF F) a < nc (toM (toS3 F)) * 3 := by
    rw [nc_eq]
    unfold occA
    omega
  refine ⟨⟨occA (kF F) a, hlt⟩, rfl, ?_⟩
  rw [vnum_entry]
  unfold occA
  simp only
  omega

theorem pidx_u (v : Fin (kk (toM (toS3 F)))) (c : Bool) : pidx F (uv _ v) c = 2 * v.val + c.toNat := by
  simp [pidx, vnum_u]

theorem pidx_w (v : Fin (kk (toM (toS3 F)))) (c : Bool) :
    pidx F (wv _ v) c = 2 * (kF F + v.val) + c.toNat := by
  simp [pidx, vnum_w, kk_eq]

theorem fin_add_one_val (v : Fin (kk (toM (toS3 F)))) :
    ((v + 1 : Fin (kk (toM (toS3 F))))).val = (v.val + 1) % kF F := by
  rw [Fin.val_add]
  rfl

theorem bitW_u1 {P Q : ℕ} (h1 : P / 2 < kF F) (h2 : P % 2 = 1) :
    bitW F P Q = (decide (Q / 2 = kF F + P / 2) && decide (Q % 2 = 1)) := by
  unfold bitW
  rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true h2)]

theorem bitW_u0 {P Q : ℕ} (h1 : P / 2 < kF F) (h2 : P % 2 = 0) : bitW F P Q = bU0 F (P / 2) Q := by
  unfold bitW
  rw [if_pos (decide_eq_true h1), if_neg (by simp [h2])]

theorem bitW_w0 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : P / 2 < 2 * kF F) (h3 : P % 2 = 0) :
    bitW F P Q = (decide (Q / 2 = (P / 2 - kF F + 1) % kF F) && decide (Q % 2 = 0)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_pos (decide_eq_true h2), if_pos (decide_eq_true h3)]

theorem bitW_w1 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : P / 2 < 2 * kF F) (h3 : P % 2 = 1) :
    bitW F P Q = (decide (Q / 2 = (P / 2 - kF F + kF F - 1) % kF F) && decide (Q % 2 = 1)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_pos (decide_eq_true h2), if_neg (by simp [h3])]

theorem bit_u1 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) :
    bitW F (pidx F (uv _ v) true) Q =
      decide (pidx F (wout _ (uv _ v, true)).1 (wout _ (uv _ v, true)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : wout _ (uv _ v, true) = (wv (toM (toS3 F)) v, true) := rfl
  rw [hw, pidx_u, pidx_w]
  generalize hP : 2 * v.val + true.toNat = P
  have e1 : P / 2 = v.val := by subst hP; simp only [Bool.toNat_true]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  rw [bitW_u1 F (by rw [e1]; exact hv) e2, e1]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_true]
  omega

theorem fin_sub_one_val (v : Fin (kk (toM (toS3 F)))) :
    ((v - 1 : Fin (kk (toM (toS3 F))))).val = (kF F - 1 + v.val) % kF F := by
  rw [Fin.sub_def]
  show (kk (toM (toS3 F)) - (1 : Fin (kk (toM (toS3 F)))).val + v.val) % kk (toM (toS3 F)) = _
  rw [Fin.val_one]
  rfl

theorem bit_w0 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) :
    bitW F (pidx F (wv _ v) false) Q =
      decide (pidx F (wout _ (wv _ v, false)).1 (wout _ (wv _ v, false)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : wout _ (wv _ v, false) = (uv (toM (toS3 F)) (v + 1), false) := rfl
  rw [hw, pidx_u, pidx_w, fin_add_one_val]
  generalize hP : 2 * (kF F + v.val) + false.toNat = P
  have e1 : P / 2 = kF F + v.val := by subst hP; simp only [Bool.toNat_false]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [Bool.toNat_false]; omega
  rw [bitW_w0 F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1,
    show kF F + v.val - kF F + 1 = v.val + 1 by omega]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_false]
  omega

theorem bit_w1 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) :
    bitW F (pidx F (wv _ v) true) Q =
      decide (pidx F (wout _ (wv _ v, true)).1 (wout _ (wv _ v, true)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : wout _ (wv _ v, true) = (uv (toM (toS3 F)) (v - 1), true) := rfl
  rw [hw, pidx_u, pidx_w, fin_sub_one_val]
  generalize hP : 2 * (kF F + v.val) + true.toNat = P
  have e1 : P / 2 = kF F + v.val := by subst hP; simp only [Bool.toNat_true]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  rw [bitW_w1 F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1,
    show kF F + v.val - kF F + kF F - 1 = kF F - 1 + v.val by omega]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_true]
  omega

theorem pidx_g (j : Fin (nc (toM (toS3 F)))) (l : Fin 6) (r : Fin 3) (c : Bool) :
    pidx F (gv _ j l r) c = 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + c.toNat := by
  simp only [pidx, vnum_g, kk_eq]
  ring

theorem bitW_g0 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 0) :
    bitW F P Q = (decide (Q / 2 = 2 * kF F + 18 * ((P / 2 - 2 * kF F) / 18) +
      3 * ((P / 2 - 2 * kF F) % 18 / 3) + ((P / 2 - 2 * kF F) % 3 + 1) % 3) && decide (Q % 2 = 0)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_pos (decide_eq_true h3)]

theorem bitW_g1 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 1)
    (h4 : (P / 2 - 2 * kF F) % 18 / 3 < 5) :
    bitW F P Q = (decide (Q / 2 = P / 2 + 3) && decide (Q % 2 = 1)) := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3]), if_pos (decide_eq_true h4)]

theorem bitW_gx {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 1)
    (h4 : ¬ (P / 2 - 2 * kF F) % 18 / 3 < 5) :
    bitW F P Q = bX F (3 * ((P / 2 - 2 * kF F) / 18) + (P / 2 - 2 * kF F) % 3) Q := by
  unfold bitW
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3]), if_neg (by simp [h4])]

theorem bit_g0 (j : Fin (nc (toM (toS3 F)))) (l : Fin 6) (r : Fin 3) (Q : ℕ) :
    bitW F (pidx F (gv _ j l r) false) Q =
      decide (pidx F (wout _ (gv _ j l r, false)).1 (wout _ (gv _ j l r, false)).2 = Q) := by
  have hw : wout _ (gv _ j l r, false) = (gv (toM (toS3 F)) j l (r + 1), false) := rfl
  rw [hw, pidx_g, pidx_g]
  have hr1 : (r + 1 : Fin 3).val = (r.val + 1) % 3 := by rw [Fin.val_add]; rfl
  rw [hr1]
  have hl := l.2
  have hr := r.2
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + false.toNat = P
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 3 * l.val + r.val := by
    subst hP; simp only [Bool.toNat_false]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [Bool.toNat_false]; omega
  rw [bitW_g0 F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1]
  have f1 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) / 18 = j.val := by omega
  have f2 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) % 18 / 3 = l.val := by omega
  have f3 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) % 3 = r.val := by omega
  rw [f1, f2, f3]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_false]
  omega

theorem bit_g1 (j : Fin (nc (toM (toS3 F)))) (l : Fin 6) (r : Fin 3) (hl5 : l.val < 5) (Q : ℕ) :
    bitW F (pidx F (gv _ j l r) true) Q =
      decide (pidx F (wout _ (gv _ j l r, true)).1 (wout _ (gv _ j l r, true)).2 = Q) := by
  have hw : wout _ (gv _ j l r, true) = (gv (toM (toS3 F)) j ⟨l.val + 1, by omega⟩ r, true) := by
    simp [wout, gv, hl5]
  rw [hw, pidx_g, pidx_g]
  have hr := r.2
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + true.toNat = P
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 3 * l.val + r.val := by
    subst hP; simp only [Bool.toNat_true]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  have f2 : (P / 2 - 2 * kF F) % 18 / 3 < 5 := by rw [e1]; omega
  rw [bitW_g1 F (by rw [e1]; omega) (by rw [e1]; omega) e2 f2, e1]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_true]
  omega

theorem noneBef_iff (v o : ℕ) : noneBef F v o = true ↔ ∀ p < o, varN F p ≠ v := by
  simp [noneBef]

theorem vk_val (o : Fin (nc (toM (toS3 F)) * 3)) : (vk (toM (toS3 F)) o).val = varN F o.val := by
  rw [← var_val F o.val o.2]
  rfl

theorem occK_ne_iff (v : Fin (kk (toM (toS3 F)))) :
    (occK (toM (toS3 F)) v).Nonempty ↔ ∃ p < nO F, varN F p = v.val := by
  constructor
  · rintro ⟨o, ho⟩
    simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    refine ⟨o.val, by rw [nO_eq]; exact o.2, ?_⟩
    rw [← vk_val, ho]
  · rintro ⟨p, hp, hv⟩
    rw [nO_eq] at hp
    refine ⟨⟨p, hp⟩, ?_⟩
    simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    rw [vk_val]
    exact hv

theorem min_char (v : Fin (kk (toM (toS3 F)))) (h : (occK (toM (toS3 F)) v).Nonempty)
    (o : Fin (nc (toM (toS3 F)) * 3)) :
    (occK (toM (toS3 F)) v).min' h = o ↔ (varN F o.val = v.val ∧ ∀ p < o.val, varN F p ≠ v.val) := by
  constructor
  · rintro rfl
    obtain ⟨h1, -⟩ := min_occK (toM (toS3 F)) h
    refine ⟨by rw [← vk_val, h1], fun p hp hpv => ?_⟩
    have hp' : p < nc (toM (toS3 F)) * 3 := lt_trans hp ((occK (toM (toS3 F)) v).min' h).2
    have hmem : (⟨p, hp'⟩ : Fin _) ∈ occK (toM (toS3 F)) v := by
      simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      rw [vk_val]
      exact hpv
    have := Finset.min'_le _ _ hmem
    exact absurd hp (not_lt.mpr this)
  · rintro ⟨h1, h2⟩
    have hmem : o ∈ occK (toM (toS3 F)) v := by
      simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      rw [vk_val]
      exact h1
    apply le_antisymm (Finset.min'_le _ _ hmem)
    by_contra hc
    push Not at hc
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    exact h2 _ hc (by rw [← vk_val, hm])

theorem bit_u0 (v : Fin (kk (toM (toS3 F)))) (Q : ℕ) (hQ : Q < 2 * NF F) :
    bitW F (pidx F (uv _ v) false) Q =
      decide (pidx F (wout _ (uv _ v, false)).1 (wout _ (uv _ v, false)).2 = Q) := by
  have hv : v.val < kF F := v.2
  rw [pidx_u]
  generalize hP : 2 * v.val + false.toNat = P
  have e1 : P / 2 = v.val := by subst hP; simp only [Bool.toNat_false]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [Bool.toNat_false]; omega
  rw [bitW_u0 F (by rw [e1]; exact hv) e2, e1]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold bU0
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : (occK (toM (toS3 F)) v).Nonempty
  · have hw : wout _ (uv _ v, false) = (entry (toM (toS3 F)) ((occK _ v).min' h), true) := by
      simp [wout, uv, h]
    rw [hw]
    simp only [pidx, Bool.toNat_true]
    obtain ⟨hmv, hmb⟩ := (min_char F v h ((occK (toM (toS3 F)) v).min' h)).mp rfl
    constructor
    · rintro (⟨⟨⟨hq1, hent⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · obtain ⟨o, ho1, ho2⟩ := entry_of_ent F (by omega) hent
        have hom : (occK (toM (toS3 F)) v).min' h = o :=
          (min_char F v h o).mpr ⟨by rw [ho1]; exact hvar, by rw [ho1]; exact (noneBef_iff F _ _).mp hnb⟩
        rw [hom, ho2]
        omega
      · obtain ⟨p, hp, hpv⟩ := (occK_ne_iff F v).mp h
        exact absurd hpv ((noneBef_iff F _ _).mp hnb p hp)
    · intro hQe
      left
      obtain ⟨hE, hO⟩ := ent_entry F ((occK (toM (toS3 F)) v).min' h)
      have hq2 : Q / 2 = (vnum (toM (toS3 F)) (entry (toM (toS3 F)) ((occK _ v).min' h))).val := by omega
      refine ⟨⟨⟨by omega, by rw [hq2]; exact hE⟩, by rw [hq2, hO]; exact hmv⟩, ?_⟩
      rw [hq2, hO]
      exact (noneBef_iff F _ _).mpr hmb
  · have hw : wout _ (uv _ v, false) = (wv (toM (toS3 F)) v, false) := by simp [wout, uv, h]
    rw [hw, pidx_w]
    simp only [Bool.toNat_false]
    constructor
    · rintro (⟨⟨⟨hq1, hent⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · exfalso
        obtain ⟨o, ho1, ho2⟩ := entry_of_ent F (by omega) hent
        apply h
        exact (occK_ne_iff F v).mpr ⟨o.val, by rw [nO_eq]; exact o.2, by rw [ho1]; exact hvar⟩
      · omega
    · intro hQe
      right
      exact ⟨⟨by omega, by omega⟩,
        (noneBef_iff F _ _).mpr fun p hp hpv => h ((occK_ne_iff F v).mpr ⟨p, hp, hpv⟩)⟩

theorem noneBtw_iff (v o s : ℕ) : noneBtw F v o s = true ↔ ∀ p < s, o < p → varN F p ≠ v := by
  simp only [noneBtw, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · intro h p hp hop hv
    rcases h p hp with h1 | h1
    · exact h1 hop
    · exact h1 hv
  · intro h p hp
    by_cases hop : o < p
    · exact Or.inr (h p hp hop)
    · exact Or.inl hop

theorem varN_eq_iff (o p : Fin (nc (toM (toS3 F)) * 3)) :
    var (toM (toS3 F)) p = var (toM (toS3 F)) o ↔ varN F p.val = varN F o.val := by
  rw [← var_val F p.val p.2, ← var_val F o.val o.2, Fin.val_inj]

theorem occOf_val (j : Fin (nc (toM (toS3 F)))) (r : Fin 3) :
    (occOf (toM (toS3 F)) j r).val = 3 * j.val + r.val := by
  simp [occOf, finProdFinEquiv_apply_val]
  ring

theorem bit_gx (j : Fin (nc (toM (toS3 F)))) (r : Fin 3) (Q : ℕ) (hQ : Q < 2 * NF F) :
    bitW F (pidx F (gv _ j 5 r) true) Q =
      decide (pidx F (wout _ (gv _ j 5 r, true)).1 (wout _ (gv _ j 5 r, true)).2 = Q) := by
  have hr := r.2
  rw [pidx_g]
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * (5 : Fin 6).val + r.val) + true.toNat = P
  have h5 : (5 : Fin 6).val = 5 := rfl
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 15 + r.val := by
    subst hP; simp only [Bool.toNat_true, h5]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  have f4 : ¬ (P / 2 - 2 * kF F) % 18 / 3 < 5 := by rw [e1]; omega
  rw [bitW_gx F (by rw [e1]; omega) (by rw [e1]; omega) e2 f4, e1]
  have f5 : 3 * ((2 * kF F + 18 * j.val + 15 + r.val - 2 * kF F) / 18) +
      (2 * kF F + 18 * j.val + 15 + r.val - 2 * kF F) % 3 = (occOf (toM (toS3 F)) j r).val := by
    rw [occOf_val]; omega
  rw [f5]
  set o := occOf (toM (toS3 F)) j r with ho
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold bX
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hwo : (wout _ (gv _ j 5 r, true)) = if o < succ (toM (toS3 F)) o then
      (entry (toM (toS3 F)) (succ (toM (toS3 F)) o), true) else (wv (toM (toS3 F)) (vk (toM (toS3 F)) o), false) := by
    simp [wout, gv, ho]
  rw [hwo]
  by_cases hs : o < succ (toM (toS3 F)) o
  · rw [if_pos hs]
    simp only [pidx, Bool.toNat_true]
    have hsv : varN F (succ (toM (toS3 F)) o).val = varN F o.val :=
      (varN_eq_iff F o _).mp (var_succ _ o)
    have hsc := (succ_char (toM (toS3 F)) o (succ (toM (toS3 F)) o)).mp rfl
    have hbtw : ∀ p < (succ (toM (toS3 F)) o).val, o.val < p → varN F p ≠ varN F o.val := by
      intro p hp hop hpv
      rcases hsc.2 with ⟨-, hno⟩ | ⟨hle, -⟩
      · have hp' : p < nc (toM (toS3 F)) * 3 := lt_trans hp (succ (toM (toS3 F)) o).2
        exact hno ⟨p, hp'⟩ hop hp ((varN_eq_iff F o ⟨p, hp'⟩).mpr hpv)
      · exact absurd hs (not_lt.mpr hle)
    constructor
    · rintro (⟨⟨⟨⟨hq1, hent⟩, hlt⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · obtain ⟨o', ho1, ho2⟩ := entry_of_ent F (by omega) hent
        have hso : succ (toM (toS3 F)) o = o' := by
          rw [succ_char]
          refine ⟨(varN_eq_iff F o o').mpr (by rw [ho1]; exact hvar), Or.inl ⟨by
            rw [Fin.lt_def, ho1]; exact hlt, fun p hp1 hp2 hpv => ?_⟩⟩
          rw [Fin.lt_def] at hp1 hp2
          rw [ho1] at hp2
          exact (noneBtw_iff F _ _ _).mp hnb p.val hp2 hp1 ((varN_eq_iff F o p).mp hpv)
        rw [hso, ho2]
        omega
      · exact absurd hsv ((noneBtw_iff F _ _ _).mp hnb _ (by rw [nO_eq]; exact (succ _ o).2) hs)
    · intro hQe
      left
      obtain ⟨hE, hO⟩ := ent_entry F (succ (toM (toS3 F)) o)
      have hq2 : Q / 2 = (vnum (toM (toS3 F)) (entry (toM (toS3 F)) (succ (toM (toS3 F)) o))).val := by omega
      refine ⟨⟨⟨⟨by omega, by rw [hq2]; exact hE⟩, by rw [hq2, hO]; exact hs⟩, by rw [hq2, hO]; exact hsv⟩, ?_⟩
      rw [hq2, hO]
      exact (noneBtw_iff F _ _ _).mpr hbtw
  · rw [if_neg hs]
    simp only [pidx, Bool.toNat_false, vnum_w, kk_eq, vk_val]
    have hlast := (last_iff (toM (toS3 F)) o).mp hs
    have hnone : ∀ p < nO F, o.val < p → varN F p ≠ varN F o.val := by
      intro p hp hop hpv
      rw [nO_eq] at hp
      have := hlast ⟨p, hp⟩ ((varN_eq_iff F o ⟨p, hp⟩).mpr hpv)
      exact absurd hop (not_lt.mpr this)
    constructor
    · rintro (⟨⟨⟨⟨hq1, hent⟩, hlt⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · exfalso
        obtain ⟨o', ho1, ho2⟩ := entry_of_ent F (by omega) hent
        exact hnone o'.val (by rw [nO_eq]; exact o'.2) (by rw [ho1]; exact hlt) (by rw [ho1]; exact hvar)
      · omega
    · intro hQe
      right
      exact ⟨⟨by omega, by omega⟩, (noneBtw_iff F _ _ _).mpr hnone⟩

theorem ptE_sv (n : ℕ) (p : Fin n × Bool) : ((ptE n).symm p).val = p.1.val * 2 + p.2.toNat := rfl

theorem bit_spec (y : Vx (toM (toS3 F))) (c : Bool) (Q : ℕ) (hQ : Q < 2 * NF F) :
    bitW F (pidx F y c) Q = decide (pidx F (wout _ (y, c)).1 (wout _ (y, c)).2 = Q) := by
  rcases y with v | v | ⟨j, l, r⟩
  · cases c
    · exact bit_u0 F v Q hQ
    · exact bit_u1 F v Q
  · cases c
    · exact bit_w0 F v Q
    · exact bit_w1 F v Q
  · cases c
    · exact bit_g0 F j l r Q
    · by_cases hl : l.val < 5
      · exact bit_g1 F j l r hl Q
      · have h5 : l = 5 := Fin.ext (by have := l.2; simp; omega)
        subst h5
        exact bit_gx F j r Q hQ

/-- The machine's output is the encoded port table of `toM (toS3 F)`. -/
theorem redW_eq : redW F = OMA.R_mo_156324_R1.encodeWire (wireF (toM (toS3 F))) := by
  have hN := NN_eq F
  apply mat_ext (n := 2 * NF F)
  · simp [redW]
  · rw [length_encodeWire, hN]
  intro P Q hP hQ
  have hlt : P * (2 * NF F) + Q < 2 * NF F * (2 * NF F) := by nlinarith
  rw [show redW F = (List.range (2 * NF F * (2 * NF F))).map
      (fun i => bitW F (i / (2 * NF F)) (i % (2 * NF F))) from rfl,
    List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range, (dm hQ).1, (dm hQ).2]
  have hP' : P < 2 * NN (toM (toS3 F)) := by rw [hN]; exact hP
  have hQ' : Q < 2 * NN (toM (toS3 F)) := by rw [hN]; exact hQ
  have e := encodeWire_getD (wireF (toM (toS3 F))) ⟨P, hP'⟩ ⟨Q, hQ'⟩
  rw [show P * (2 * NF F) + Q = (⟨P, hP'⟩ : Fin (2 * NN (toM (toS3 F)))).val * (2 * NN (toM (toS3 F))) +
    (⟨Q, hQ'⟩ : Fin (2 * NN (toM (toS3 F)))).val by simp [hN], e]
  set z := ptE (NN (toM (toS3 F))) ⟨P, hP'⟩ with hz
  set y := (vnum (toM (toS3 F))).symm z.1 with hy
  have hPy : P = pidx F y z.2 := by
    have h1 : (ptE_val (NN (toM (toS3 F))) ⟨P, hP'⟩) = _ := rfl
    have hv := ptE_val (NN (toM (toS3 F))) ⟨P, hP'⟩
    simp only [pidx, hy, Equiv.apply_symm_apply]
    rw [← hz] at hv
    simp only at hv
    omega
  rw [hPy, bit_spec F y z.2 Q hQ]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  have hw : wireF (toM (toS3 F)) z = (vnum (toM (toS3 F)) (wout _ (y, z.2)).1, (wout _ (y, z.2)).2) := rfl
  rw [hw]
  have hQv := ptE_val (NN (toM (toS3 F))) ⟨Q, hQ'⟩
  simp only at hQv
  constructor
  · intro h
    rw [← (ptE (NN (toM (toS3 F)))).apply_symm_apply (vnum (toM (toS3 F)) (wout _ (y, z.2)).1,
      (wout _ (y, z.2)).2)]
    congr 1
    apply Fin.ext
    rw [ptE_sv]
    simp only [pidx] at h
    simp only
    omega
  · intro h
    have := congrArg (fun t => ((ptE (NN (toM (toS3 F)))).symm t).val) h
    simp only [Equiv.symm_apply_apply, ptE_sv] at this
    simp only [pidx]
    omega

end C

end P156
