/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Lab

/-! # Backward direction: a good labelling of the gadget graph gives a not-all-equal assignment -/

namespace G43
open OMA.S_mo_43679

def sg : Lab → ℤ
  | .O => 1
  | .I => -1
  | .M => 0

theorem sg_flip (a : Lab) : sg a.flip = - sg a := by cases a <;> rfl

theorem okv_mod {a b c : Lab} (h : okv a b c) : (sg a + sg b + sg c) % 3 = 0 := by
  revert h; cases a <;> cases b <;> cases c <;> decide

theorem eqM_of_sg {a : Lab} (h : sg a = 0) : a = .M := by cases a <;> simp_all [sg]

/-- Lemma 5.1 of Bulteau et al. for the buoy: the bridge is the middle edge of a path. -/
theorem buoy {x0 x1 x2 a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 : Lab}
    (c1 : a00 = x1.flip) (c2 : b00 = x2.flip) (c3 : b10 = a01.flip) (c4 : b20 = a02.flip)
    (c5 : b01 = a10.flip) (c6 : b11 = a11.flip) (c7 : b21 = a12.flip)
    (c8 : b02 = a20.flip) (c9 : b12 = a21.flip) (c10 : b22 = a22.flip)
    (hx : okv x0 x1 x2) (ha0 : okv a00 a01 a02) (ha1 : okv a10 a11 a12) (ha2 : okv a20 a21 a22)
    (hb0 : okv b00 b01 b02) (hb1 : okv b10 b11 b12) (hb2 : okv b20 b21 b22) : x0 = .M := by
  apply eqM_of_sg
  have e1 := okv_mod hx
  have e2 := okv_mod ha0
  have e3 := okv_mod ha1
  have e4 := okv_mod ha2
  have e5 := okv_mod hb0
  have e6 := okv_mod hb1
  have e7 := okv_mod hb2
  subst c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  simp only [sg_flip] at e2 e5 e6 e7
  have h0 : sg x0 = 1 ∨ sg x0 = -1 ∨ sg x0 = 0 := by cases x0 <;> simp [sg]
  omega

theorem okv_M {a b : Lab} (h : okv .M a b) : a ≠ .M ∧ b = a.flip := by
  revert h; cases a <;> cases b <;> decide

theorem okv_noM {a b c : Lab} (h : okv a b c) (ha : a ≠ .M) (hb : b ≠ .M) (hc : c ≠ .M) :
    (a = .O ∧ b = .O ∧ c = .O) ∨ (a = .I ∧ b = .I ∧ c = .I) := by
  revert h ha hb hc; cases a <;> cases b <;> cases c <;> decide

theorem flip_ne_M {a : Lab} (h : a ≠ .M) : a.flip ≠ .M := by cases a <;> simp_all [Lab.flip]

/-- On the clause path, three occurrence labels that agree on being `O` (none of them `M`) violate the
vertex patterns: an all-equal clause has no good labelling. -/
theorem clause_contra (a b c0 c1 c2 : Lab) (h : (c0 == .O) = (c1 == .O) ∧ (c1 == .O) = (c2 == .O))
    (hc0 : c0 ≠ .M) (hc1 : c1 ≠ .M) (hc2 : c2 ≠ .M) (h1 : okv a c0.flip c1.flip) (h2 : okv a.flip b c2.flip)
    (hb : b ≠ .M) : False := by
  revert h hc0 hc1 hc2 h1 h2 hb; cases a <;> cases b <;> cases c0 <;> cases c1 <;> cases c2 <;> decide

/-! Template facts used below. -/

/-- The ten buoy edges `(a, k, b, k')` (offsets from `U μ`): port `k` of `U μ + a` is port `k'` of `U μ + b`;
and the bridge `(1, 0, 0, 0)`. -/
def bE : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 2, 0), (1, 2, 5, 0), (2, 1, 6, 0), (2, 2, 7, 0), (3, 0, 5, 1), (3, 1, 6, 1), (3, 2, 7, 1),
   (4, 0, 5, 2), (4, 1, 6, 2), (4, 2, 7, 2), (1, 0, 0, 0)]

def ck_bE : Bool := (List.range 20).all fun μ => bE.all fun e =>
  tn (U μ + e.1) e.2.1 == U μ + e.2.2.1 && lrp (U μ + e.1) e.2.1 == e.2.2.2

/-- Every port of a tree vertex `A r, B r, B' r` leads to a subdivision vertex, at a port other than `0`. -/
def ck_tree : Bool := (List.range 9).all fun d => (List.range 3).all fun k =>
  tn (7 + d) k == 176 || (decide (16 ≤ tn (7 + d) k) && (tn (7 + d) k - 16) % 8 == 0 &&
    decide (tn (7 + d) k < 176) && lrp (7 + d) k != 0)

theorem ck_bE_ok : ck_bE = true := by decide +kernel
theorem ck_tree_ok : ck_tree = true := by decide +kernel

theorem P_bE {μ : ℕ} (hμ : μ < 20) {a k b k' : ℕ} (he : (a, k, b, k') ∈ bE) :
    tn (U μ + a) k = U μ + b ∧ lrp (U μ + a) k = k' := by
  have h := ck_bE_ok
  simp only [ck_bE, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact h μ hμ _ he

theorem P_tree {d k : ℕ} (hd : d < 9) (hk : k < 3) : tn (7 + d) k = 176 ∨
    (16 ≤ tn (7 + d) k ∧ (tn (7 + d) k - 16) % 8 = 0 ∧ tn (7 + d) k < 176 ∧ lrp (7 + d) k ≠ 0) := by
  have h := ck_tree_ok
  simp only [ck_tree, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h d hd k hk with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3, h4⟩

theorem f3_val {k : ℕ} (hk : k < 3) : (f3 k).val = k := by simp [f3, Nat.mod_eq_of_lt hk]
theorem bE_bd : ∀ e ∈ bE, e.1 < 8 ∧ e.2.1 < 3 ∧ e.2.2.1 < 8 := by decide
theorem ULv_eq (r : Fin 3) : (ULv r).val = U (3 + 6 * r.val) := by simp only [ULv, U]; omega
theorem f3_two : f3 2 = 2 := rfl

theorem tmpl_r (r : ℕ) (hr : r < 3) :
    tn (U (3 + 6 * r)) 1 = 7 + 3 * r ∧ lrp (U (3 + 6 * r)) 1 = 1 ∧
    tn (U (2 + 6 * r)) 1 = 8 + 3 * r ∧ lrp (U (2 + 6 * r)) 1 = 0 ∧
    tn (U (2 + 6 * r)) 2 = 7 + 3 * r ∧ lrp (U (2 + 6 * r)) 2 = 0 := by
  interval_cases r <;> decide

theorem tmpl_c :
    tn (U 5) 2 = 0 ∧ lrp (U 5) 2 = 1 ∧ tn (U 5) 1 = 8 ∧ lrp (U 5) 1 = 1 ∧
    tn (U 11) 2 = 0 ∧ lrp (U 11) 2 = 2 ∧ tn (U 11) 1 = 11 ∧ lrp (U 11) 1 = 1 ∧
    tn (U 17) 2 = 1 ∧ lrp (U 17) 2 = 2 ∧ tn (U 17) 1 = 14 ∧ lrp (U 17) 1 = 1 ∧
    tn 0 0 = 1 ∧ lrp 0 0 = 0 ∧ tn 1 1 = U 0 ∧ lrp 1 1 = 1 := by decide

section Back
variable (Φ : Inst)

/-- Labels of block `j` by local indices. -/
def ll (l : Vx Φ → Fin 3 → Lab) (j : Fin (nc Φ)) (i k : ℕ) : Lab :=
  if h : i < 176 then l (j, ⟨i, h⟩) (f3 k) else .M

variable {Φ} {l : Vx Φ → Fin 3 → Lab}

theorem ll_Bv (j : Fin (nc Φ)) (r : Fin 3) : ll Φ l j (8 + 3 * r.val) 2 = l (j, Bv r) 2 := by
  have h : 8 + 3 * r.val < 176 := by omega
  simp only [ll, h, dif_pos, f3_two]
  rfl

theorem ll_ULv (j : Fin (nc Φ)) (r : Fin 3) : ll Φ l j (U (3 + 6 * r.val)) 2 = l (j, ULv r) 2 := by
  rw [← ULv_eq]
  simp only [ll, dif_pos (ULv _).isLt, Fin.eta, f3_two]

theorem var_lin (j : Fin (nc Φ)) :
    var Φ (lin Φ j 0) = (Φ.clauses.get j).1 ∧ var Φ (lin Φ j 1) = (Φ.clauses.get j).2.1 ∧
    var Φ (lin Φ j 2) = (Φ.clauses.get j).2.2 := by
  simp only [var, lin, Equiv.symm_apply_apply]
  exact ⟨rfl, rfl, rfl⟩

variable (hl : (graph Φ).Good l)
include hl

theorem cons_loc (j : Fin (nc Φ)) {i k : ℕ} (hi : i < 176) (hk : k < 3) (ht : tn i k < 176) :
    ll Φ l j (tn i k) (lrp i k) = (ll Φ l j i k).flip := by
  have h := hl.1 (j, ⟨i, hi⟩) (f3 k)
  change l (gnb Φ _ _) (grp Φ _ _) = _ at h
  have hg : gnb Φ (j, ⟨i, hi⟩) (f3 k) = (j, ⟨tn i k, ht⟩) := by
    simp only [gnb, f3_val hk, ht, dif_pos]
  have hr : grp Φ (j, ⟨i, hi⟩) (f3 k) = f3 (lrp i k) := by
    simp only [grp, f3_val hk, ht, if_pos]
  rw [hg, hr] at h
  simp only [ll, hi, ht, dif_pos]
  exact h

theorem ok_loc (j : Fin (nc Φ)) {i : ℕ} (hi : i < 176) : okv (ll Φ l j i 0) (ll Φ l j i 1) (ll Φ l j i 2) := by
  have h := hl.2 (j, ⟨i, hi⟩)
  simp only [ll, hi, dif_pos]
  exact h

/-- In a good labelling, the edge from each subdivision vertex `U μ` into its buoy (port 0) is labelled
`M`: it is the middle edge of a path. -/
theorem bridge (j : Fin (nc Φ)) {μ : ℕ} (hμ : μ < 20) : ll Φ l j (U μ) 0 = .M := by
  have hU : ∀ a, a < 8 → U μ + a < 176 := by intro a ha; unfold U; omega
  have C : ∀ a k b k', (a, k, b, k') ∈ bE → ll Φ l j (U μ + b) k' = (ll Φ l j (U μ + a) k).flip := by
    intro a k b k' he
    obtain ⟨h1, h2⟩ := P_bE hμ he
    obtain ⟨ha, hk, hb⟩ := bE_bd (a, k, b, k') he
    have := cons_loc hl j (hU a ha) hk (by rw [h1]; exact hU b hb)
    rw [h1, h2] at this
    exact this
  have hx := buoy (C 1 1 2 0 (by decide)) (C 1 2 5 0 (by decide)) (C 2 1 6 0 (by decide))
    (C 2 2 7 0 (by decide)) (C 3 0 5 1 (by decide)) (C 3 1 6 1 (by decide)) (C 3 2 7 1 (by decide))
    (C 4 0 5 2 (by decide)) (C 4 1 6 2 (by decide)) (C 4 2 7 2 (by decide))
    (ok_loc hl j (hU 1 (by norm_num))) (ok_loc hl j (hU 2 (by norm_num))) (ok_loc hl j (hU 3 (by norm_num)))
    (ok_loc hl j (hU 4 (by norm_num))) (ok_loc hl j (hU 5 (by norm_num))) (ok_loc hl j (hU 6 (by norm_num)))
    (ok_loc hl j (hU 7 (by norm_num)))
  have := C 1 0 0 0 (by decide)
  rw [hx] at this
  simpa [Lab.flip] using this

theorem uports (j : Fin (nc Φ)) {μ : ℕ} (hμ : μ < 20) :
    ll Φ l j (U μ) 1 ≠ .M ∧ ll Φ l j (U μ) 2 = (ll Φ l j (U μ) 1).flip :=
  okv_M (by have := ok_loc hl j (i := U μ) (by unfold U; omega); rwa [bridge hl j hμ] at this)

theorem xfer (j : Fin (nc Φ)) {μ : ℕ} (hμ : μ < 20) (hq : tn (U μ) 2 < 176) :
    ll Φ l j (tn (U μ) 2) (lrp (U μ) 2) = (ll Φ l j (tn (U μ) 1) (lrp (U μ) 1)).flip := by
  have hUi : U μ < 176 := by unfold U; omega
  have h1 : tn (U μ) 1 < 176 := by
    have := P_range hUi (k := 1) (by norm_num)
    have hd := P_dng hUi (k := 1) (by norm_num)
    have : tn (U μ) 1 ≠ 176 := fun h => by have := (hd.mp h).2; omega
    omega
  have c1 := cons_loc hl j hUi (k := 1) (by norm_num) h1
  have c2 := cons_loc hl j hUi (k := 2) (by norm_num) hq
  have hu := uports hl j hμ
  rw [c2, hu.2, c1]

theorem link_lab (j : Fin (nc Φ)) (r : Fin 3) :
    l (gnb Φ (j, Bv r) 2) 2 = (l (j, Bv r) 2).flip ∧
    gnb Φ (j, Bv r) 2 = ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) := by
  have h := hl.1 (j, Bv r) 2
  change l (gnb Φ _ _) (grp Φ _ _) = _ at h
  have hr : grp Φ (j, Bv r) 2 = 2 := by simp only [grp]; rw [if_neg (by have := tn_Bv r; simp_all)]
  rw [hr] at h
  refine ⟨h, ?_⟩
  have h16 : (Bv r).val < 16 := by simp only [Bv]; omega
  simp only [gnb, dif_neg (show ¬ tn (Bv r).val (2 : Fin 3).val < 176 by have := tn_Bv r; simp_all),
    if_pos h16, f3_Bv]

theorem link_lab' (j : Fin (nc Φ)) (r : Fin 3) :
    l (gnb Φ (j, ULv r) 2) 2 = (l (j, ULv r) 2).flip ∧
    gnb Φ (j, ULv r) 2 = ((unl Φ (succ Φ (lin Φ j r))).1, Bv (unl Φ (succ Φ (lin Φ j r))).2) := by
  have h := hl.1 (j, ULv r) 2
  change l (gnb Φ _ _) (grp Φ _ _) = _ at h
  have hr : grp Φ (j, ULv r) 2 = 2 := by simp only [grp]; rw [if_neg (by have := tn_ULv r; simp_all)]
  rw [hr] at h
  refine ⟨h, ?_⟩
  have h16 : ¬ (ULv r).val < 16 := by simp only [ULv]; omega
  simp only [gnb, dif_neg (show ¬ tn (ULv r).val (2 : Fin 3).val < 176 by have := tn_ULv r; simp_all),
    if_neg h16, f3_ULv]

theorem tree (j : Fin (nc Φ)) {i : ℕ} (h7 : 7 ≤ i) (h16 : i < 16) :
    (ll Φ l j i 0 = .O ∧ ll Φ l j i 1 = .O ∧ ll Φ l j i 2 = .O) ∨
    (ll Φ l j i 0 = .I ∧ ll Φ l j i 1 = .I ∧ ll Φ l j i 2 = .I) := by
  have hi : i < 176 := by omega
  have hnm : ∀ k < 3, ll Φ l j i k ≠ .M := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, i = 7 + d := ⟨i - 7, by omega⟩
    rcases P_tree (d := d) (by omega) hk with h | ⟨h1, h2, h3, h4⟩
    · obtain ⟨hd, rfl⟩ := (P_dng hi hk).mp h
      have hs := (P_dshape hi hd).1 h16
      set r : Fin 3 := ⟨(7 + d - 8) / 3, hs.1⟩ with hr
      have hB : (⟨7 + d, hi⟩ : Fin 176) = Bv r := by ext; simp only [Bv, hr]; omega
      obtain ⟨hlab, hg⟩ := link_lab hl j r
      rw [hg] at hlab
      have hu := uports hl (unl Φ (pred Φ (lin Φ j r))).1 (μ := 3 + 6 * (unl Φ (pred Φ (lin Φ j r))).2.val)
        (by omega)
      have h2 : ll Φ l (unl Φ (pred Φ (lin Φ j r))).1 (U (3 + 6 * (unl Φ (pred Φ (lin Φ j r))).2.val)) 2
          = l ((unl Φ (pred Φ (lin Φ j r))).1, ULv (unl Φ (pred Φ (lin Φ j r))).2) 2 := by
        rw [← ULv_eq]
        simp only [ll, dif_pos (ULv _).isLt, Fin.eta, f3_two]
      intro hM
      have hM' : l (j, Bv r) 2 = .M := by
        simp only [ll, hi, dif_pos] at hM
        rw [← hB]; exact hM
      rw [hM'] at hlab
      rw [h2.symm, hu.2] at hlab
      exact flip_ne_M hu.1 hlab
    · have c := cons_loc hl j hi hk h3
      have hμ : tn (7 + d) k = U ((tn (7 + d) k - 16) / 8) := by unfold U; omega
      have hμ20 : (tn (7 + d) k - 16) / 8 < 20 := by omega
      have hu := uports hl j hμ20
      have hrp := (P_rp hi hk h3).1
      intro hM
      rw [hM, hμ] at c
      rcases (show lrp (7 + d) k = 1 ∨ lrp (7 + d) k = 2 by omega) with e | e
      · rw [e] at c; exact hu.1 c
      · rw [e, hu.2] at c; exact flip_ne_M hu.1 c
  exact okv_noM (ok_loc hl j hi) (hnm 0 (by norm_num)) (hnm 1 (by norm_num)) (hnm 2 (by norm_num))

/-- State of occurrence `o`: whether `B` of that occurrence is a claw centre. -/
def st (o : Fin (nc Φ * 3)) : Bool := ll Φ l (unl Φ o).1 (8 + 3 * (unl Φ o).2.val) 0 == .O

theorem tree_eq (j : Fin (nc Φ)) {i : ℕ} (h7 : 7 ≤ i) (h16 : i < 16) :
    ll Φ l j i 1 = ll Φ l j i 0 ∧ ll Φ l j i 2 = ll Φ l j i 0 := by
  rcases tree hl j h7 h16 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]

/-- The next occurrence of the same variable has the same state. -/
theorem st_succ (o : Fin (nc Φ * 3)) : st (l := l) (succ Φ o) = st (l := l) o := by
  have hlin : lin Φ (unl Φ o).1 (unl Φ o).2 = o := lin_unl Φ o
  obtain ⟨hlk, hg⟩ := link_lab' hl (unl Φ o).1 (unl Φ o).2
  rw [hg, hlin] at hlk
  have hr3 := (unl Φ o).2.isLt
  have hr3' := (unl Φ (succ Φ o)).2.isLt
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := tmpl_r (unl Φ o).2.val hr3
  have a := tree_eq hl (unl Φ (succ Φ o)).1 (i := 8 + 3 * (unl Φ (succ Φ o)).2.val) (by omega) (by omega)
  have c := (uports hl (unl Φ o).1 (μ := 3 + 6 * (unl Φ o).2.val) (by omega)).2
  have d := cons_loc hl (unl Φ o).1 (i := U (3 + 6 * (unl Φ o).2.val)) (k := 1) (by unfold U; omega)
    (by norm_num) (by rw [t1]; omega)
  rw [t1, t2] at d
  have e := tree_eq hl (unl Φ o).1 (i := 7 + 3 * (unl Φ o).2.val) (by omega) (by omega)
  have f := xfer hl (unl Φ o).1 (μ := 2 + 6 * (unl Φ o).2.val) (by omega) (by rw [t5]; omega)
  rw [t5, t6, t3, t4] at f
  have key : ll Φ l (unl Φ (succ Φ o)).1 (8 + 3 * (unl Φ (succ Φ o)).2.val) 0 =
      ll Φ l (unl Φ o).1 (8 + 3 * (unl Φ o).2.val) 0 := by
    calc _ = ll Φ l (unl Φ (succ Φ o)).1 (8 + 3 * (unl Φ (succ Φ o)).2.val) 2 := a.2.symm
      _ = (l ((unl Φ o).1, ULv (unl Φ o).2) 2).flip := by rw [ll_Bv]; exact hlk
      _ = (ll Φ l (unl Φ o).1 (U (3 + 6 * (unl Φ o).2.val)) 2).flip := by rw [ll_ULv]
      _ = (ll Φ l (unl Φ o).1 (7 + 3 * (unl Φ o).2.val) 1).flip.flip.flip := by
        rw [c, d]; simp only [Lab.flip_flip]
      _ = (ll Φ l (unl Φ o).1 (7 + 3 * (unl Φ o).2.val) 0).flip := by rw [e.1, Lab.flip_flip]
      _ = _ := by rw [f, Lab.flip_flip]
  unfold st
  rw [key]

/-- The assignment read off the labelling. -/
def tau (x : Fin Φ.numVars) : Bool :=
  if h : (occ Φ x).Nonempty then st (l := l) ((occ Φ x).min' h) else false

/-- Every occurrence has the state of its variable, `tau`. -/
theorem st_tau (o : Fin (nc Φ * 3)) : st (l := l) o = tau (l := l) (var Φ o) := by
  induction' h : o.val using Nat.strong_induction_on with n ih generalizing o
  by_cases hb : ∃ o', o' < o ∧ var Φ o' = var Φ o
  · have hp := pred_lt Φ o hb
    have := ih (pred Φ o).val (by rw [← h]; exact hp) (pred Φ o) rfl
    rw [var_pred] at this
    rw [← this, ← st_succ hl (pred Φ o), succ_pred]
  · have hne : (occ Φ (var Φ o)).Nonempty := ⟨o, mem_occ Φ o⟩
    have hmin : (occ Φ (var Φ o)).min' hne = o := by
      apply le_antisymm (Finset.min'_le _ _ (mem_occ Φ o))
      apply Finset.le_min'
      intro y hy
      by_contra hc
      push Not at hc
      exact hb ⟨y, hc, by simpa [occ] using hy⟩
    simp only [tau, hne, dif_pos, hmin]

theorem clause_nae (j : Fin (nc Φ)) :
    ¬ (st (l := l) (lin Φ j 0) = st (l := l) (lin Φ j 1) ∧ st (l := l) (lin Φ j 1) = st (l := l) (lin Φ j 2)) := by
  have hs : ∀ r : Fin 3, st (l := l) (lin Φ j r) = (ll Φ l j (8 + 3 * r.val) 0 == .O) := by
    intro r; simp only [st, unl_lin]
  rw [hs 0, hs 1, hs 2]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩ := tmpl_c
  have x5 := xfer hl j (μ := 5) (by norm_num) (by rw [e1]; norm_num)
  rw [e1, e2, e3, e4] at x5
  have x11 := xfer hl j (μ := 11) (by norm_num) (by rw [e5]; norm_num)
  rw [e5, e6, e7, e8] at x11
  have x17 := xfer hl j (μ := 17) (by norm_num) (by rw [e9]; norm_num)
  rw [e9, e10, e11, e12] at x17
  have p12 := cons_loc hl j (i := 0) (k := 0) (by norm_num) (by norm_num) (by rw [e13]; norm_num)
  rw [e13, e14] at p12
  have c11 := cons_loc hl j (i := 1) (k := 1) (by norm_num) (by norm_num) (by rw [e15]; decide)
  rw [e15, e16] at c11
  have hb1 : ll Φ l j 1 1 ≠ .M := by
    intro hM; rw [hM] at c11; exact (uports hl j (μ := 0) (by norm_num)).1 c11
  have ok0 := ok_loc hl j (i := 0) (by norm_num)
  have ok1 := ok_loc hl j (i := 1) (by norm_num)
  have nm : ∀ i, 7 ≤ i → i < 16 → ll Φ l j i 0 ≠ .M := by
    intro i h7 h16
    rcases tree hl j h7 h16 with ⟨a, -, -⟩ | ⟨a, -, -⟩ <;> rw [a] <;> decide
  rw [x5, x11, (tree_eq hl j (i := 8) (by norm_num) (by norm_num)).1,
    (tree_eq hl j (i := 11) (by norm_num) (by norm_num)).1] at ok0
  rw [p12, x17, (tree_eq hl j (i := 14) (by norm_num) (by norm_num)).1] at ok1
  intro h
  exact clause_contra _ _ _ _ _ h (nm 8 (by norm_num) (by norm_num)) (nm 11 (by norm_num) (by norm_num))
    (nm 14 (by norm_num) (by norm_num)) ok0 ok1 hb1

/-- A good labelling of the gadget graph gives a not-all-equal assignment (`tau`). -/
theorem backward : Φ.Feasible := by
  refine ⟨tau (l := l), fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨v0, v1, v2⟩ := var_lin (Φ := Φ) j
  have := clause_nae hl j
  rw [st_tau hl, st_tau hl, st_tau hl, v0, v1, v2] at this
  exact this

end Back
end G43
