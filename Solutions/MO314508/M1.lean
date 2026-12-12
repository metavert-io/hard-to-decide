/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import TM2Core.DirectedHamiltonian
import TM2Core.Glue
import OMAStatements.S_mo_314508

/-!
# mo-314508, part 1: cyclic sequences and the gadget

The gadget for a digraph on `n` vertices with arc predicate `A` (on `ℕ`): vertices `0 .. 8n` of
`Fin (8n+1)`. On `[0, 4n)` the 4-split of the digraph: vertex `v` becomes the path
`4v — 4v+1 — 4v+2 — 4v+3`, and an arc `u → v` (`u ≠ v`) becomes the edge `{4u+3, 4v}`. On
`[4n, 8n]` a cycle of length `4n+1`. The 4-split is bipartite, its cycles have length at most
`4n`, and the extra cycle is the only odd cycle; so two cycles of lengths differing by one exist
iff the 4-split has a `4n`-cycle iff the digraph is Hamiltonian.
-/

namespace MO314508

open SimpleGraph

/-! ### Cyclic sequences -/

theorem fin_one_val {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : Fin L).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- An injective cyclic sequence `F : Fin L → V` (`L ≥ 2`) of consecutively adjacent vertices gives a
copy of `cycleGraph L` in `G`. -/
theorem isContained_of_cyclic {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (F : Fin L → V) (hF : Function.Injective F) (hadj : ∀ i, G.Adj (F i) (F (i + 1))) :
    cycleGraph L ⊑ G := by
  refine ⟨⟨⟨F, fun {u v} huv => ?_⟩, hF⟩⟩
  rcases (cycleGraph_adj').mp huv with h | h
  · have h1 : u - v = 1 := Fin.ext (h.trans (fin_one_val hL).symm)
    rw [sub_eq_iff_eq_add.mp h1, add_comm]
    exact (hadj v).symm
  · have h1 : v - u = 1 := Fin.ext (h.trans (fin_one_val hL).symm)
    rw [sub_eq_iff_eq_add.mp h1, add_comm]
    exact hadj u

/-- A copy of `cycleGraph L` in `G` gives such a cyclic sequence. -/
theorem cyclic_of_isContained {V : Type*} {G : SimpleGraph V} {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (h : cycleGraph L ⊑ G) :
    ∃ F : Fin L → V, Function.Injective F ∧ ∀ i, G.Adj (F i) (F (i + 1)) := by
  obtain ⟨c⟩ := h
  refine ⟨c, c.injective, fun i => c.toHom.map_adj ?_⟩
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  exact fin_one_val hL

/-- `G` has two cycles whose lengths differ by one iff, for some `L ≥ 3`, both `cycleGraph L` and
`cycleGraph (L + 1)` embed in `G`. -/
theorem has_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_314508.HasNearlyEqualCyclePair G ↔
      ∃ L, 3 ≤ L ∧ cycleGraph L ⊑ G ∧ cycleGraph (L + 1) ⊑ G := by
  constructor
  · rintro ⟨u, v, c, d, hc, hd, hlen⟩
    have h3 := hc.three_le_length
    exact ⟨c.length, h3, (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc, rfl⟩,
      (cycleGraph_isContained_iff (by omega)).mpr ⟨v, d, hd, hlen⟩⟩
  · rintro ⟨L, hL, h1, h2⟩
    obtain ⟨u, c, hc, hcl⟩ := (cycleGraph_isContained_iff (by omega)).mp h1
    obtain ⟨v, d, hd, hdl⟩ := (cycleGraph_isContained_iff (by omega)).mp h2
    exact ⟨u, v, c, d, hc, hd, by omega⟩

/-- Cyclic sequence of length `L` (`L ≥ 3`) in a graph on `Fin N`, as values in `ℕ`. -/
def Cyc (R : ℕ → ℕ → Prop) (L : ℕ) [NeZero L] (F : Fin L → ℕ) : Prop :=
  Function.Injective F ∧ ∀ i, R (F i) (F (i + 1))

theorem fin_succ_eq {L : ℕ} [NeZero L] (k : ℕ) (hk : k + 1 < L) :
    (⟨k + 1, hk⟩ : Fin L) = (⟨k, by omega⟩ : Fin L) + 1 := by
  ext
  rw [Fin.val_add, fin_one_val (by omega), Nat.mod_eq_of_lt hk]

/-- A cyclic sequence's values stay on one side of a cut that its steps never cross. -/
theorem cyc_stays {L : ℕ} [NeZero L] (F : Fin L → ℕ) (P : ℕ → Prop) (R : ℕ → ℕ → Prop)
    (hR : ∀ x y, R x y → P x → P y) (hadj : ∀ i, R (F i) (F (i + 1))) (h0 : P (F 0)) :
    ∀ i, P (F i) := by
  have key : ∀ k (hk : k < L), P (F ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact h0
    | succ k ih =>
      intro hk
      rw [fin_succ_eq k hk]
      exact hR _ _ (hadj _) (ih (by omega))
  intro i
  exact key i.1 i.2

/-! ### The gadget -/

/-- Adjacency of the gadget, on natural numbers. -/
def gAdj (n : ℕ) (A : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  x ≠ y ∧
  ((x < 4 * n ∧ y < 4 * n ∧ x / 4 = y / 4 ∧ (x + 1 = y ∨ y + 1 = x)) ∨
   (x < 4 * n ∧ y < 4 * n ∧ x / 4 ≠ y / 4 ∧
      ((x % 4 = 3 ∧ y % 4 = 0 ∧ A (x / 4) (y / 4)) ∨ (y % 4 = 3 ∧ x % 4 = 0 ∧ A (y / 4) (x / 4)))) ∨
   (4 * n ≤ x ∧ 4 * n ≤ y ∧ x ≤ 8 * n ∧ y ≤ 8 * n ∧
      (x + 1 = y ∨ y + 1 = x ∨ (x = 4 * n ∧ y = 8 * n) ∨ (y = 4 * n ∧ x = 8 * n))))

theorem gAdj_symm {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) : gAdj n A y x := by
  rcases h with ⟨hne, ⟨h1, h2, h3, h4 | h4⟩ | ⟨h1, h2, h3, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ | ⟨h1, h2, h3, h4, h5⟩⟩
  · exact ⟨Ne.symm hne, Or.inl ⟨h2, h1, h3.symm, Or.inr h4⟩⟩
  · exact ⟨Ne.symm hne, Or.inl ⟨h2, h1, h3.symm, Or.inl h4⟩⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inl ⟨h2, h1, Ne.symm h3, Or.inr ⟨a, b, c⟩⟩)⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inl ⟨h2, h1, Ne.symm h3, Or.inl ⟨a, b, c⟩⟩)⟩
  · refine ⟨Ne.symm hne, Or.inr (Or.inr ⟨h2, h1, h4, h3, ?_⟩)⟩
    rcases h5 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2⟩))

/-- The gadget graph. -/
def gGraph (n : ℕ) (A : ℕ → ℕ → Prop) : SimpleGraph (Fin (8 * n + 1)) where
  Adj x y := gAdj n A x.1 y.1
  symm := ⟨fun _ _ h => gAdj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem gAdj_lt {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : x < 4 * n) :
    y < 4 * n := by
  rcases h with ⟨_, ⟨_, h2, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _⟩⟩ <;> omega

theorem gAdj_ge {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : 4 * n ≤ x) :
    4 * n ≤ y := by
  rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, _⟩⟩ <;> omega

theorem gAdj_parity {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : x < 4 * n) :
    (y % 2 = 0 ↔ x % 2 = 1) := by
  rcases h with ⟨_, ⟨_, _, _, h4⟩ | ⟨_, _, _, ⟨a, b, _⟩ | ⟨a, b, _⟩⟩ | ⟨h1, _⟩⟩ <;> omega

theorem gAdj_C {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : 4 * n ≤ x) :
    4 * n ≤ y ∧ y ≤ 8 * n ∧ x ≤ 8 * n ∧
      (x + 1 = y ∨ y + 1 = x ∨ (x = 4 * n ∧ y = 8 * n) ∨ (y = 4 * n ∧ x = 8 * n)) := by
  rcases h with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2, h3, h4, h5⟩⟩
  · omega
  · omega
  · exact ⟨h2, h4, h3, h5⟩

/-- Neighbours of a middle vertex (position 1 or 2) of a block. -/
theorem gAdj_mid {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : x < 4 * n)
    (hm : x % 4 = 1 ∨ x % 4 = 2) : y / 4 = x / 4 ∧ (y + 1 = x ∨ x + 1 = y) := by
  rcases h with ⟨_, ⟨_, _, h3, h4 | h4⟩ | ⟨_, _, _, ⟨a, b, _⟩ | ⟨a, b, _⟩⟩ | ⟨h1, _⟩⟩ <;> omega

/-- Neighbours of position 3: position 2 of the block, or position 0 of an arc head. -/
theorem gAdj_three {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : x < 4 * n)
    (h3 : x % 4 = 3) : y + 1 = x ∨ (y / 4 ≠ x / 4 ∧ y % 4 = 0 ∧ A (x / 4) (y / 4)) := by
  rcases h with ⟨_, ⟨_, _, h3', h4 | h4⟩ | ⟨_, _, hne, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ | ⟨h1, _⟩⟩
  · omega
  · left; omega
  · exact Or.inr ⟨Ne.symm hne, b, c⟩
  · omega
  · omega

/-- Neighbours of position 0: position 1 of the block, or position 3 of an arc tail. -/
theorem gAdj_zero {n : ℕ} {A : ℕ → ℕ → Prop} {x y : ℕ} (h : gAdj n A x y) (hx : x < 4 * n)
    (h0 : x % 4 = 0) : x + 1 = y ∨ (y / 4 ≠ x / 4 ∧ y % 4 = 3 ∧ A (y / 4) (x / 4)) := by
  rcases h with ⟨_, ⟨_, _, h3', h4 | h4⟩ | ⟨_, _, hne, ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ | ⟨h1, _⟩⟩
  · left; omega
  · omega
  · omega
  · exact Or.inr ⟨Ne.symm hne, a, c⟩
  · omega

/-! ### Cycles of the gadget -/

theorem fin_sub_one_add_one {L : ℕ} [NeZero L] (i : Fin L) : i - 1 + 1 = i := sub_add_cancel i 1

theorem fin_sub_one_ne_add_one {L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin L) : i - 1 ≠ i + 1 := by
  intro h
  have h2 : (2 : Fin L) = 0 := by
    have : (i + 1) - (i - 1) = 0 := by rw [h, sub_self]
    have e : (i + 1) - (i - 1) = 1 + 1 := by abel
    rw [e] at this
    have h11 : (1 : Fin L) + 1 = 2 := by
      ext; rw [Fin.val_add, fin_one_val (by omega)]
      simp [Nat.mod_eq_of_lt (by omega : 2 < L)]
    rw [h11] at this; exact this
  have := congrArg Fin.val h2
  simp [Nat.mod_eq_of_lt (by omega : 2 < L)] at this

/-- A cyclic sequence inside the 4-split part has even length. -/
theorem cyc_even {n L : ℕ} [NeZero L] {A : ℕ → ℕ → Prop} (F : Fin L → ℕ)
    (hadj : ∀ i, gAdj n A (F i) (F (i + 1))) (hB : ∀ i, F i < 4 * n) : L % 2 = 0 := by
  have key : ∀ k (hk : k < L), F ⟨k, hk⟩ % 2 = (F 0 + k) % 2 := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := gAdj_parity (hadj ⟨k, by omega⟩) (hB _)
      rw [← fin_succ_eq k hk] at h2
      omega
  have hL : 0 < L := Nat.pos_of_neZero L
  have hlast : (⟨L - 1, by omega⟩ : Fin L) + 1 = 0 := by
    ext
    rw [Fin.val_add]
    by_cases h1 : L = 1
    · subst h1; simp
    · rw [fin_one_val (by omega)]; simp [Nat.sub_add_cancel hL]
  have h2 := gAdj_parity (hadj ⟨L - 1, by omega⟩) (hB _)
  rw [hlast] at h2
  have h3 := key (L - 1) (by omega)
  omega

/-- A cyclic sequence inside the 4-split part has length at most `4n`. -/
theorem cyc_le {n L : ℕ} (F : Fin L → ℕ) (hinj : Function.Injective F) (hB : ∀ i, F i < 4 * n) :
    L ≤ 4 * n := by
  have := Fintype.card_le_of_injective (fun i : Fin L => (⟨F i, hB i⟩ : Fin (4 * n)))
    (fun i j h => hinj (congrArg Fin.val h))
  simpa using this

/-- A cyclic sequence inside the odd cycle has length exactly `4n + 1`. -/
theorem cyc_C {n L : ℕ} [NeZero L] (hL : 3 ≤ L) {A : ℕ → ℕ → Prop} (F : Fin L → ℕ)
    (hinj : Function.Injective F) (hadj : ∀ i, gAdj n A (F i) (F (i + 1)))
    (hC : ∀ i, 4 * n ≤ F i) : L = 4 * n + 1 := by
  have hle : ∀ i, F i ≤ 8 * n := fun i => (gAdj_C (hadj i) (hC i)).2.2.1
  have hsucc : ∀ i, ∃ j, F j = (if F i = 8 * n then 4 * n else F i + 1) := by
    intro i
    have ha := gAdj_C (gAdj_symm (by simpa only [fin_sub_one_add_one] using hadj (i - 1))) (hC i)
    have hb := gAdj_C (hadj i) (hC i)
    have hne : F (i - 1) ≠ F (i + 1) := fun h => fin_sub_one_ne_add_one hL i (hinj h)
    by_cases h8 : F i = 8 * n
    · rw [if_pos h8]
      by_cases hA : F (i - 1) = 4 * n
      · exact ⟨i - 1, hA⟩
      · exact ⟨i + 1, by omega⟩
    · rw [if_neg h8]
      by_cases hA : F (i - 1) = F i + 1
      · exact ⟨i - 1, hA⟩
      · exact ⟨i + 1, by omega⟩
  have hreach : ∀ k, ∃ j, F j = 4 * n + (F 0 - 4 * n + k) % (4 * n + 1) := by
    intro k
    induction k with
    | zero => exact ⟨0, by have := hC 0; have := hle 0; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨j', hj'⟩ := hsucc j
      refine ⟨j', ?_⟩
      rw [hj'] 
      have hm : (F 0 - 4 * n + (k + 1)) % (4 * n + 1) =
          ((F 0 - 4 * n + k) % (4 * n + 1) + 1) % (4 * n + 1) := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hm]
      have hr := Nat.mod_lt (F 0 - 4 * n + k) (show 4 * n + 1 > 0 by omega)
      split_ifs with h8
      · rw [hj] at h8
        have : (F 0 - 4 * n + k) % (4 * n + 1) = 4 * n := by omega
        rw [this, show 4 * n + 1 = 4 * n + 1 from rfl, Nat.mod_self]; omega
      · rw [hj] at h8 ⊢
        rw [Nat.mod_eq_of_lt (by omega : (F 0 - 4 * n + k) % (4 * n + 1) + 1 < 4 * n + 1)]
        omega
  have hsurj : Function.Surjective (fun i : Fin L => (⟨F i - 4 * n, by have := hle i; omega⟩ : Fin (4 * n + 1))) := by
    intro y
    obtain ⟨j, hj⟩ := hreach (y.1 + (4 * n + 1) - (F 0 - 4 * n))
    refine ⟨j, Fin.ext ?_⟩
    simp only
    have h0 := hle 0
    have hy := y.2
    have : (F 0 - 4 * n + (y.1 + (4 * n + 1) - (F 0 - 4 * n))) % (4 * n + 1) = y.1 := by
      rw [show F 0 - 4 * n + (y.1 + (4 * n + 1) - (F 0 - 4 * n)) = y.1 + (4 * n + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    omega
  have hinj' : Function.Injective (fun i : Fin L => (⟨F i - 4 * n, by have := hle i; omega⟩ : Fin (4 * n + 1))) := by
    intro i j h
    have := congrArg Fin.val h
    simp only at this
    exact hinj (by have := hC i; have := hC j; omega)
  have := Fintype.card_congr (Equiv.ofBijective _ ⟨hinj', hsurj⟩)
  simpa using this

end MO314508
