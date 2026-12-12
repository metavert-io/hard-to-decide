/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.RedC1

/-! # Correctness of the explicit description, part 2: adjacency bits and the whole output -/

namespace G43
open OMA.S_mo_43679 Computability Turing

theorem tab_get (k i i' : ℕ) (hi : i < 176) (hi' : i' < 176) :
    (tab k).getD (176 * i + i') false = decide (tn i k = i') := by
  unfold tab
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  have h1 : (176 * i + i') / 176 = i := by omega
  have h2 : (176 * i + i') % 176 = i' := by omega
  simp [h1, h2]

theorem dng_bv (i : ℕ) : (dng i = true ∧ i < 16) ↔ bvq i = true := by
  simp only [dng, bvq, U, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem dng_ul (i : ℕ) : (dng i = true ∧ ¬ i < 16) ↔ ulq i = true := by
  simp only [dng, ulq, U, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega

theorem bvq_spec {i : ℕ} (h : bvq i = true) : (i - 8) / 3 < 3 ∧ i = 8 + 3 * ((i - 8) / 3) := by
  simp only [bvq, Bool.or_eq_true, decide_eq_true_eq] at h; omega

theorem ulq_spec {i : ℕ} (h : ulq i = true) : (i - 40) / 48 < 3 ∧ i = 40 + 48 * ((i - 40) / 48) := by
  simp only [ulq, Bool.or_eq_true, decide_eq_true_eq] at h; omega

theorem arB (b P : ℕ) : b = 40 + 48 * (P % 3) + 176 * (P / 3) ↔
    (ulq (b % 176) = true ∧ P = 3 * (b / 176) + (b % 176 - 40) / 48) := by
  have hP := Nat.div_add_mod P 3
  have hr := Nat.mod_lt P (show 3 > 0 by norm_num)
  have hb := Nat.div_add_mod b 176
  have hu := Nat.mod_lt b (show 176 > 0 by norm_num)
  generalize P % 3 = r at *
  generalize P / 3 = q at *
  generalize b % 176 = u at *
  generalize b / 176 = v at *
  subst hP hb
  simp only [ulq, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hv : v = q := by omega
    have hu' : u = 40 + 48 * r := by omega
    subst hv hu'
    interval_cases r <;> simp
  · rintro ⟨(h1 | h1) | h1, h2⟩ <;> subst h1 <;> omega

theorem arU (b S : ℕ) : b = 8 + 3 * (S % 3) + 176 * (S / 3) ↔
    (bvq (b % 176) = true ∧ S = 3 * (b / 176) + (b % 176 - 8) / 3) := by
  have hP := Nat.div_add_mod S 3
  have hr := Nat.mod_lt S (show 3 > 0 by norm_num)
  have hb := Nat.div_add_mod b 176
  have hu := Nat.mod_lt b (show 176 > 0 by norm_num)
  generalize S % 3 = r at *
  generalize S / 3 = q at *
  generalize b % 176 = u at *
  generalize b / 176 = v at *
  subst hP hb
  simp only [bvq, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hv : v = q := by omega
    have hu' : u = 8 + 3 * r := by omega
    subst hv hu'
    interval_cases r <;> simp
  · rintro ⟨(h1 | h1) | h1, h2⟩ <;> subst h1 <;> omega

theorem arL (b J t0 t1 t2 : ℕ) :
    ((t0 < 176 ∧ b = t0 + 176 * J) ∨ (t1 < 176 ∧ b = t1 + 176 * J) ∨ (t2 < 176 ∧ b = t2 + 176 * J)) ↔
      (J = b / 176 ∧ ((t0 = b % 176 ∨ t1 = b % 176) ∨ t2 = b % 176)) := by
  have hb := Nat.div_add_mod b 176
  have hu := Nat.mod_lt b (show 176 > 0 by norm_num)
  generalize b % 176 = u at *
  generalize b / 176 = v at *
  subst hb
  constructor
  · rintro (⟨h2, h⟩ | ⟨h2, h⟩ | ⟨h2, h⟩)
    · exact ⟨by omega, Or.inl (Or.inl (by omega))⟩
    · exact ⟨by omega, Or.inl (Or.inr (by omega))⟩
    · exact ⟨by omega, Or.inr (by omega)⟩
  · rintro ⟨hJ, (h | h) | h⟩
    · left; exact ⟨by omega, by omega⟩
    · right; left; exact ⟨by omega, by omega⟩
    · right; right; exact ⟨by omega, by omega⟩

theorem lt3 (v w N : ℕ) (h1 : v < N) (h2 : w < 3) : 3 * v + w < N * 3 := by omega

theorem div176 {b N : ℕ} (h : b < N * 176) : b / 176 < N := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

theorem ex3 (P : Fin 3 → Prop) : (∃ k, P k) ↔ P 0 ∨ P 1 ∨ P 2 := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem prop_final {A T0 T1 T2 D I16 X0 X1 X2 BP BS LOC C1 C2 : Prop} (l0 : T0) (l1 : T1) (l2 : ¬T2 ↔ D)
    (hloc : ((T0 ∧ X0) ∨ (T1 ∧ X1) ∨ (T2 ∧ X2)) ↔ LOC) (hB : (D ∧ I16 ∧ BP) ↔ C2)
    (hU : (D ∧ ¬I16 ∧ BS) ↔ C1) :
    (A ∧ (((T0 ∧ X0) ∨ (¬T0 ∧ I16 ∧ BP) ∨ (¬T0 ∧ ¬I16 ∧ BS)) ∨
          ((T1 ∧ X1) ∨ (¬T1 ∧ I16 ∧ BP) ∨ (¬T1 ∧ ¬I16 ∧ BS)) ∨
          ((T2 ∧ X2) ∨ (¬T2 ∧ I16 ∧ BP) ∨ (¬T2 ∧ ¬I16 ∧ BS)))) ↔ (A ∧ ((LOC ∨ C1) ∨ C2)) := by
  constructor
  · rintro ⟨hA, (h | ⟨h0, -⟩ | ⟨h0, -⟩) | (h | ⟨h1', -⟩ | ⟨h1', -⟩) | (h | h | h)⟩
    · exact ⟨hA, Or.inl (Or.inl (hloc.mp (Or.inl h)))⟩
    · exact absurd l0 h0
    · exact absurd l0 h0
    · exact ⟨hA, Or.inl (Or.inl (hloc.mp (Or.inr (Or.inl h))))⟩
    · exact absurd l1 h1'
    · exact absurd l1 h1'
    · exact ⟨hA, Or.inl (Or.inl (hloc.mp (Or.inr (Or.inr h))))⟩
    · exact ⟨hA, Or.inr (hB.mp ⟨l2.mp h.1, h.2⟩)⟩
    · exact ⟨hA, Or.inl (Or.inr (hU.mp ⟨l2.mp h.1, h.2⟩))⟩
  · rintro ⟨hA, (h | h) | h⟩
    · refine ⟨hA, ?_⟩
      rcases hloc.mpr h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨hd, h'⟩ := hU.mpr h
      exact ⟨hA, Or.inr (Or.inr (Or.inr (Or.inr ⟨l2.mpr hd, h'⟩)))⟩
    · obtain ⟨hd, h'⟩ := hB.mpr h
      exact ⟨hA, Or.inr (Or.inr (Or.inr (Or.inl ⟨l2.mpr hd, h'⟩)))⟩

theorem gnb_eq (Φ : Inst) (j : Fin (nc Φ)) (i : Fin 176) (k : Fin 3) (B : Fin (nc Φ * 176)) :
    eqv Φ (gnb Φ (j, i) k) = B ↔
      (tn i.val k.val < 176 ∧ B.val = tn i.val k.val + 176 * j.val) ∨
      (¬ tn i.val k.val < 176 ∧ i.val < 16 ∧
        B.val = 40 + 48 * ((pred Φ (lin Φ j (f3 ((i.val - 8) / 3)))).val % 3) +
          176 * ((pred Φ (lin Φ j (f3 ((i.val - 8) / 3)))).val / 3)) ∨
      (¬ tn i.val k.val < 176 ∧ ¬ i.val < 16 ∧
        B.val = 8 + 3 * ((succ Φ (lin Φ j (f3 ((i.val - 40) / 48)))).val % 3) +
          176 * ((succ Φ (lin Φ j (f3 ((i.val - 40) / 48)))).val / 3)) := by
  unfold gnb
  dsimp only
  rw [Fin.ext_iff]
  split_ifs with h1 h2
  · simp only [eqv, finProdFinEquiv_apply_val, h1, true_and, not_true_eq_false, false_and, or_false] <;>
      first | exact eq_comm | exact Iff.rfl
  · simp only [eqv, finProdFinEquiv_apply_val, h1, h2, unl, ULv, finProdFinEquiv_symm_apply, Fin.coe_divNat,
      Fin.coe_modNat, false_and, not_false_eq_true, true_and, not_true_eq_false, false_or, or_false] <;>
      first | exact eq_comm | exact Iff.rfl
  · simp only [eqv, finProdFinEquiv_apply_val, h1, h2, unl, Bv, finProdFinEquiv_symm_apply, Fin.coe_divNat,
      Fin.coe_modNat, false_and, not_false_eq_true, true_and, false_or] <;>
      first | exact eq_comm | exact Iff.rfl

/-- `pred` through `sucR`. -/
theorem pred_iff (F : ThreeSATInstance) (o : Fin (nc (toM (toS3 F)) * 3)) (X : ℕ)
    (hX : X < nc (toM (toS3 F)) * 3) :
    (pred (toM (toS3 F)) o).val = X ↔ sucR F X o.val = true := by
  rw [sucR_iff F X o.val hX o.isLt]
  constructor
  · intro h
    have h1 : pred (toM (toS3 F)) o = ⟨X, hX⟩ := Fin.ext h
    rw [← h1, succ_pred]
  · intro h
    have h1 : succ (toM (toS3 F)) ⟨X, hX⟩ = o := Fin.ext h
    rw [← h1, pred_succ]

theorem lin_val (Φ : Inst) (j : Fin (nc Φ)) (x : ℕ) (hx : x < 3) : (lin Φ j (f3 x)).val = 3 * j.val + x := by
  simp only [lin, finProdFinEquiv_apply_val, f3, Nat.mod_eq_of_lt hx]; ring

section E
variable (F : ThreeSATInstance)

theorem predB (a b : ℕ) (hb : b < nc (toM (toS3 F)) * 176) (hja : a / 176 < nc (toM (toS3 F))) :
    (bvq (a % 176) = true ∧
      b = 40 + 48 * ((pred (toM (toS3 F)) (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3)))).val % 3) +
        176 * ((pred (toM (toS3 F)) (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3)))).val / 3)) ↔
      (bvq (a % 176) && ulq (b % 176) &&
        sucR F (3 * (b / 176) + (b % 176 - 40) / 48) (3 * (a / 176) + (a % 176 - 8) / 3)) = true := by
  simp only [Bool.and_eq_true]
  generalize hPd : (pred (toM (toS3 F)) (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3)))).val = P
  rw [arB b P]
  constructor
  · rintro ⟨hbv, hul, hPe⟩
    obtain ⟨hr, -⟩ := bvq_spec hbv
    obtain ⟨hr', -⟩ := ulq_spec hul
    refine ⟨⟨hbv, hul⟩, ?_⟩
    have hX := lt3 _ _ _ (div176 hb) hr'
    have := (pred_iff F (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3))) _ hX).mp
      (by rw [hPd]; exact hPe)
    rwa [lin_val _ _ _ hr] at this
  · rintro ⟨⟨hbv, hul⟩, hs⟩
    obtain ⟨hr, -⟩ := bvq_spec hbv
    obtain ⟨hr', -⟩ := ulq_spec hul
    have hX := lt3 _ _ _ (div176 hb) hr'
    have := (pred_iff F (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 8) / 3))) _ hX).mpr
      (by rwa [lin_val _ _ _ hr])
    rw [hPd] at this
    exact ⟨hbv, hul, this⟩

theorem succU (a b : ℕ) (hb : b < nc (toM (toS3 F)) * 176) (hja : a / 176 < nc (toM (toS3 F))) :
    (ulq (a % 176) = true ∧
      b = 8 + 3 * ((succ (toM (toS3 F)) (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)))).val % 3) +
        176 * ((succ (toM (toS3 F)) (lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)))).val / 3)) ↔
      (ulq (a % 176) && bvq (b % 176) &&
        sucR F (3 * (a / 176) + (a % 176 - 40) / 48) (3 * (b / 176) + (b % 176 - 8) / 3)) = true := by
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hul, hbe⟩
    obtain ⟨hr, -⟩ := ulq_spec hul
    have hOl := lt3 _ _ _ hja hr
    have hlin : lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)) =
        ⟨3 * (a / 176) + (a % 176 - 40) / 48, hOl⟩ := Fin.ext (lin_val _ _ _ hr)
    rw [hlin] at hbe
    generalize hSd : (succ (toM (toS3 F)) ⟨3 * (a / 176) + (a % 176 - 40) / 48, hOl⟩).val = S at hbe
    obtain ⟨hbv, hSe⟩ := (arU b S).mp hbe
    obtain ⟨hr', -⟩ := bvq_spec hbv
    refine ⟨⟨hul, hbv⟩, ?_⟩
    have hY := lt3 _ _ _ (div176 hb) hr'
    rw [sucR_iff F _ _ hOl hY, hSd]
    exact hSe
  · rintro ⟨⟨hul, hbv⟩, hs⟩
    obtain ⟨hr, -⟩ := ulq_spec hul
    obtain ⟨hr', -⟩ := bvq_spec hbv
    have hY := lt3 _ _ _ (div176 hb) hr'
    have hOl := lt3 _ _ _ hja hr
    rw [sucR_iff F _ _ hOl hY] at hs
    have hlin : lin (toM (toS3 F)) ⟨a / 176, hja⟩ (f3 ((a % 176 - 40) / 48)) =
        ⟨3 * (a / 176) + (a % 176 - 40) / 48, hOl⟩ := Fin.ext (lin_val _ _ _ hr)
    refine ⟨hul, ?_⟩
    rw [hlin]
    exact (arU b _).mpr ⟨hbv, hs⟩

/-- The explicit bit `entry F a b` says whether `(a, b)` is an edge of the gadget graph of
`toM (toS3 F)`. -/
theorem entry_eq (a b : ℕ) (ha : a < nc (toM (toS3 F)) * 176) (hb : b < nc (toM (toS3 F)) * 176) :
    decide ((⟨a, ha⟩, ⟨b, hb⟩) ∈ gEdges (toM (toS3 F))) = entry F a b := by
  have hja : a / 176 < nc (toM (toS3 F)) := div176 ha
  have hia : a % 176 < 176 := Nat.mod_lt _ (by norm_num)
  have hib : b % 176 < 176 := Nat.mod_lt _ (by norm_num)
  have hsymm : (eqv (toM (toS3 F))).symm ⟨a, ha⟩ = (⟨a / 176, hja⟩, ⟨a % 176, hia⟩) := by
    simp only [eqv, finProdFinEquiv_symm_apply, Prod.mk.injEq]
    exact ⟨Fin.ext (by simp [Fin.coe_divNat]), Fin.ext (by simp [Fin.coe_modNat])⟩
  have hmem : (⟨a, ha⟩, ⟨b, hb⟩) ∈ gEdges (toM (toS3 F)) ↔
      (a < b ∧ ∃ k, eqv (toM (toS3 F)) (gnb (toM (toS3 F)) (⟨a / 176, hja⟩, ⟨a % 176, hia⟩) k) = ⟨b, hb⟩) := by
    unfold gEdges PG.edges
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, hsymm, Fin.mk_lt_mk] <;> rfl
  -- the template facts for `i = a % 176`
  have t0 := P_dng hia (show 0 < 3 by norm_num)
  have t1 := P_dng hia (show 1 < 3 by norm_num)
  have t2 := P_dng hia (show 2 < 3 by norm_num)
  have r0 := P_range hia (show 0 < 3 by norm_num)
  have r1 := P_range hia (show 1 < 3 by norm_num)
  have r2 := P_range hia (show 2 < 3 by norm_num)
  have l0 : tn (a % 176) 0 < 176 := by
    rcases Nat.lt_or_ge (tn (a % 176) 0) 176 with h | h
    · exact h
    · exact absurd (t0.mp (by omega)).2 (by norm_num)
  have l1 : tn (a % 176) 1 < 176 := by
    rcases Nat.lt_or_ge (tn (a % 176) 1) 176 with h | h
    · exact h
    · exact absurd (t1.mp (by omega)).2 (by norm_num)
  have l2 : ¬ tn (a % 176) 2 < 176 ↔ dng (a % 176) = true := by
    constructor
    · intro h; exact (t2.mp (by omega)).1
    · intro h; have := t2.mpr ⟨h, rfl⟩; omega
  have hloc := arL b (a / 176) (tn (a % 176) 0) (tn (a % 176) 1) (tn (a % 176) 2)
  have hB := predB F a b hb hja
  have hU := succU F a b hb hja
  rw [← dng_bv, and_assoc] at hB
  rw [← dng_ul, and_assoc] at hU
  simp only [Bool.and_eq_true] at hB hU
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hmem, ex3]
  simp only [gnb_eq, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [entry, tab_get 0 _ _ hia hib, tab_get 1 _ _ hia hib, tab_get 2 _ _ hia hib, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  exact prop_final l0 l1 l2 hloc hB hU

end E

theorem ofFn_range {α : Type} (N : ℕ) (f : Fin N → α) (f' : ℕ → α) (hf : ∀ i : Fin N, f i = f' i.val) :
    List.ofFn f = (List.range N).map f' :=
  List.ext_getElem (by simp) (fun k h1 h2 => by simp [hf])

theorem range_mul_map {α : Type} (N : ℕ) (h : ℕ → ℕ → α) : ∀ a : ℕ,
    (List.range (a * N)).map (fun k => h (k / N) (k % N)) =
      ((List.range a).map (fun i => (List.range N).map (fun j => h i j))).flatten
  | 0 => by simp
  | a + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, range_mul_map N h a, List.range_succ, List.map_append,
      List.flatten_append, List.map_map]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp_apply]
    have h1 : (a * N + j) / N = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have h2 : (a * N + j) % N = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [h1, h2]

theorem mat_eq (N : ℕ) (g : Fin N → Fin N → Bool) (h : ℕ → ℕ → Bool) (hgh : ∀ i j, g i j = h i.val j.val) :
    (List.ofFn fun i => List.ofFn fun j => g i j).flatten = (List.range (N * N)).map (fun k => h (k / N) (k % N)) := by
  rw [range_mul_map N h N]
  congr 1
  exact ofFn_range N _ _ (fun i => ofFn_range N _ _ (fun j => hgh i j))

theorem NN_eq (F : ThreeSATInstance) : NN F = nc (toM (toS3 F)) * 176 := by
  rw [nc_toM]; unfold NN; simp only [toS3]; ring

/-- The machine's output is the reduction's output. -/
theorem red_eq (F : ThreeSATInstance) :
    encode (nc (toM (toS3 F)) * 176) (gEdges (toM (toS3 F))) (2 * (nc (toM (toS3 F)) * 176)) = redB F := by
  unfold redB
  rw [NN_eq]
  unfold encode
  congr 2
  exact mat_eq _ _ _ (fun i j => entry_eq F i.val j.val i.isLt j.isLt)

end G43
