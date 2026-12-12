/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M1

/-!
# mo-314508, part 2: a `4n`-cycle of the 4-split traverses the blocks in one direction

Soundness of the 4-split, after PaperLib's `directedToUndirectedHamiltonian_sound` (3-split).
-/

namespace MO314508

theorem add_one_add_one_ne {M : ℕ} [NeZero M] (hM : 3 ≤ M) (x : Fin M) : x + 1 + 1 ≠ x := by
  intro h
  have h2 : (1 : Fin M) + 1 = 0 := by
    rw [add_assoc] at h
    exact add_left_cancel (h.trans (add_zero x).symm)
  have := congrArg Fin.val h2
  rw [Fin.val_add, fin_one_val (by omega)] at this
  simp [Nat.mod_eq_of_lt (by omega : 2 < M)] at this

section Sound

variable {n M : ℕ} [NeZero M] {A : ℕ → ℕ → Prop} (e : Fin M → ℕ)

/-- One block of a `4n`-cycle: from positions 1, 2 of a block, the cycle goes through position 3,
along an arc to position 0 of the next block, then positions 1, 2 of that block. -/
theorem cycle_step (hM : 3 ≤ M) (hinj : Function.Injective e)
    (hadj : ∀ k, gAdj n A (e k) (e (k + 1))) (hB : ∀ k, e k < 4 * n)
    (hsurj : ∀ x, x < 4 * n → ∃ k, e k = x)
    (k : Fin M) (h1 : e k % 4 = 1) (h2 : e (k + 1) = e k + 1) :
    e (k + 1 + 1 + 1 + 1) % 4 = 1 ∧ e (k + 1 + 1 + 1 + 1 + 1) = e (k + 1 + 1 + 1 + 1) + 1 ∧
      A (e k / 4) (e (k + 1 + 1 + 1 + 1) / 4) := by
  -- position 3
  have hp2 : e (k + 1) % 4 = 2 := by omega
  have hm2 := gAdj_mid (hadj (k + 1)) (hB _) (Or.inr hp2)
  have hn2 : e (k + 1 + 1) ≠ e k := fun h => add_one_add_one_ne hM k (hinj h)
  have he2 : e (k + 1 + 1) = e k + 2 := by omega
  -- arc to position 0 of the next block
  have hp3 : e (k + 1 + 1) % 4 = 3 := by omega
  have hn3 : e (k + 1 + 1 + 1) ≠ e (k + 1) := fun h => add_one_add_one_ne hM (k + 1) (hinj h)
  have h3' := gAdj_three (hadj (k + 1 + 1)) (hB _) hp3
  rcases h3' with h3' | ⟨hblk, hpos0, harc⟩
  · exact absurd (by omega) hn3
  -- position 1 of the next block is right after position 0
  have hlt3 := hB (k + 1 + 1 + 1)
  obtain ⟨j, hj⟩ := hsurj (e (k + 1 + 1 + 1) + 1) (by omega)
  have hpj : e j % 4 = 1 := by omega
  have hjm := gAdj_mid (gAdj_symm (by simpa only [fin_sub_one_add_one] using hadj (j - 1))) (hB j)
    (Or.inl hpj)
  have hjp := gAdj_mid (hadj j) (hB j) (Or.inl hpj)
  have hjne : e (j - 1) ≠ e (j + 1) := fun h => fin_sub_one_ne_add_one hM j (hinj h)
  have hj4 : j = k + 1 + 1 + 1 + 1 := by
    have hcases : e (j - 1) = e (k + 1 + 1 + 1) ∨ e (j + 1) = e (k + 1 + 1 + 1) := by omega
    rcases hcases with h | h
    · have := hinj h
      rw [← this, fin_sub_one_add_one]
    · exfalso
      have hjk : j + 1 = (k + 1 + 1) + 1 := hinj h
      have hj2 : j = k + 1 + 1 := add_right_cancel hjk
      rw [hj2] at hj
      omega
  rw [hj4] at hj hpj
  -- position 2 of the next block
  have hn5 : e (k + 1 + 1 + 1 + 1 + 1) ≠ e (k + 1 + 1 + 1) :=
    fun h => add_one_add_one_ne hM (k + 1 + 1 + 1) (hinj h)
  have h5' := gAdj_mid (hadj (k + 1 + 1 + 1 + 1)) (hB _) (Or.inl hpj)
  refine ⟨hpj, by omega, ?_⟩
  have hq1 : e k / 4 = e (k + 1 + 1) / 4 := by omega
  have hq2 : e (k + 1 + 1 + 1 + 1) / 4 = e (k + 1 + 1 + 1) / 4 := by omega
  rw [hq1, hq2]
  exact harc

end Sound

/-- Orient a `4n`-cycle so that it starts at vertex `1` and steps to vertex `2`. -/
theorem oriented {n M : ℕ} [NeZero M] (hM : 3 ≤ M) {A : ℕ → ℕ → Prop} (hn : 1 ≤ n) (e : Fin M → ℕ)
    (hinj : Function.Injective e) (hadj : ∀ k, gAdj n A (e k) (e (k + 1))) (hB : ∀ k, e k < 4 * n)
    (hsurj : ∀ x, x < 4 * n → ∃ k, e k = x) :
    ∃ e' : Fin M → ℕ, Function.Injective e' ∧ (∀ k, gAdj n A (e' k) (e' (k + 1))) ∧
      (∀ k, e' k < 4 * n) ∧ (∀ x, x < 4 * n → ∃ k, e' k = x) ∧ e' 0 % 4 = 1 ∧ e' 1 = e' 0 + 1 := by
  obtain ⟨k0, hk0⟩ := hsurj 1 (by omega)
  have hm := gAdj_mid (gAdj_symm (by simpa only [fin_sub_one_add_one] using hadj (k0 - 1))) (hB k0)
    (by omega)
  have hp := gAdj_mid (hadj k0) (hB k0) (by omega)
  have hne : e (k0 - 1) ≠ e (k0 + 1) := fun h => fin_sub_one_ne_add_one hM k0 (hinj h)
  by_cases h2 : e (k0 + 1) = 2
  · refine ⟨fun k => e (k0 + k), fun a b h => add_left_cancel (hinj h), fun k => ?_, fun k => hB _,
      fun x hx => ?_, by simp only [add_zero]; omega, by simp only [add_zero]; omega⟩
    · show gAdj n A (e (k0 + k)) (e (k0 + (k + 1)))
      rw [← add_assoc]; exact hadj _
    · obtain ⟨k, hk⟩ := hsurj x hx
      exact ⟨k - k0, by simp only [add_sub_cancel]; exact hk⟩
  · have h2' : e (k0 - 1) = 2 := by omega
    refine ⟨fun k => e (k0 - k), fun a b h => ?_, fun k => ?_, fun k => hB _,
      fun x hx => ?_, by simp only [sub_zero]; omega, by simp only [sub_zero]; omega⟩
    · have := hinj h
      exact (sub_right_inj).mp this
    · have h := hadj (k0 - k - 1)
      rw [fin_sub_one_add_one, sub_sub] at h
      exact gAdj_symm h
    · obtain ⟨k, hk⟩ := hsurj x hx
      exact ⟨k0 - k, by simp only [sub_sub_cancel]; exact hk⟩

/-- Soundness of the 4-split: a cycle through all `4n` vertices of the 4-split gives a directed
Hamiltonian cycle. -/
theorem sound_split {n : ℕ} (hn : 2 ≤ n) (D : Digraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v (hu : u < n) (hv : v < n), A u v → D.Adj ⟨u, hu⟩ ⟨v, hv⟩)
    [NeZero (4 * n)] (e : Fin (4 * n) → ℕ) (hinj : Function.Injective e)
    (hadj : ∀ k, gAdj n A (e k) (e (k + 1))) (hB : ∀ k, e k < 4 * n) : D.IsHamiltonian := by
  have hM : 3 ≤ 4 * n := by omega
  have hsurj : ∀ x, x < 4 * n → ∃ k, e k = x := by
    have hs := (Finite.injective_iff_surjective (f := fun k : Fin (4 * n) => (⟨e k, hB k⟩ : Fin (4 * n)))).mp
      (fun a b h => hinj (congrArg Fin.val h))
    intro x hx
    obtain ⟨k, hk⟩ := hs ⟨x, hx⟩
    exact ⟨k, congrArg Fin.val hk⟩
  obtain ⟨e, hinj, hadj, hB, hsurj, h0, h1⟩ := oriented hM (by omega) e hinj hadj hB hsurj
  let idx : ℕ → Fin (4 * n) := fun m => ⟨(4 * m) % (4 * n), Nat.mod_lt _ (by omega)⟩
  have hidx0 : idx 0 = 0 := Fin.ext (by simp [idx])
  have hidx : ∀ m, idx (m + 1) = idx m + 1 + 1 + 1 + 1 := by
    intro m
    apply Fin.ext
    simp only [idx, Fin.val_add, fin_one_val (by omega : 2 ≤ 4 * n)]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
    congr 1
  have hind : ∀ m, e (idx m) % 4 = 1 ∧ e (idx m + 1) = e (idx m) + 1 := by
    intro m
    induction m with
    | zero => rw [hidx0]; exact ⟨h0, by simpa using h1⟩
    | succ m ih =>
      have hs := cycle_step e hM hinj hadj hB hsurj (idx m) ih.1 ih.2
      rw [hidx m]
      exact ⟨hs.1, hs.2.1⟩
  have hstep : ∀ m, A (e (idx m) / 4) (e (idx (m + 1)) / 4) := by
    intro m
    have hs := cycle_step e hM hinj hadj hB hsurj (idx m) (hind m).1 (hind m).2
    rw [hidx m]
    exact hs.2.2
  let g : Fin n → Fin n := fun i => ⟨e (idx i.1) / 4, by have := hB (idx i.1); omega⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hq : e (idx i.1) / 4 = e (idx j.1) / 4 := congrArg Fin.val hij
    have hri := (hind i.1).1
    have hrj := (hind j.1).1
    have heq : e (idx i.1) = e (idx j.1) := by omega
    have := congrArg Fin.val (hinj heq)
    simp only [idx] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  let gE : Fin n ≃ Fin n := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  rw [Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)]
  refine ⟨(finCongr (Fintype.card_fin n)).trans gE, fun i => ?_⟩
  let i0 : Fin n := finCongr (Fintype.card_fin n) i
  let i1 : Fin n := ⟨(i0.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext : idx (i0.1 + 1) = idx i1.1 := by
    apply Fin.ext
    simp only [idx, i1]
    by_cases hlt : i0.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
    · have : i0.1 + 1 = n := by omega
      rw [this]
      simp
  have hA' := hstep i0.1
  rw [hnext] at hA'
  have harg2 : finCongr (Fintype.card_fin n)
      ⟨(i.1 + 1) % Fintype.card (Fin n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ = i1 := by
    ext; simp [i0, i1, Fintype.card_fin]
  change D.Adj (gE i0) (gE (finCongr (Fintype.card_fin n)
    ⟨(i.1 + 1) % Fintype.card (Fin n), Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩))
  rw [harg2]
  exact hA _ _ _ _ hA'

end MO314508
