/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Vfy
import G43.RedC2

/-! # Verifier correctness, part 0: counting lemmas, the framed input, binary expansions -/

namespace G43
open OMA.S_mo_43679

theorem cnt_range (N : ℕ) (Q : ℕ → Bool) :
    ((List.range N).filter Q).length = ((Finset.range N).filter (fun k => Q k = true)).card := by
  simp only [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card, Bool.decide_eq_true]

theorem cnt_fin (N : ℕ) (Q : ℕ → Bool) :
    ((List.range N).filter Q).length = (Finset.univ.filter (fun k : Fin N => Q k.val = true)).card := by
  rw [cnt_range]
  apply Finset.card_bij' (fun k hk => (⟨k, by simp at hk; exact hk.1⟩ : Fin N)) (fun v _ => v.val)
  case hi =>
    intro a ha
    have h2 := (Finset.mem_filter.mp ha).2
    simp [h2]
  case hj =>
    intro v hv
    have h2 := (Finset.mem_filter.mp hv).2
    simp [h2]
  case left_inv => intro a ha; rfl
  case right_inv => intro v hv; rfl

theorem cnt_pair (n : ℕ) (Q : ℕ → Bool) :
    ((List.range (n * n)).filter Q).length =
      (Finset.univ.filter (fun e : Fin n × Fin n => Q (e.1.val * n + e.2.val) = true)).card := by
  rw [cnt_fin]
  apply Finset.card_equiv finProdFinEquiv.symm
  intro k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, finProdFinEquiv_symm_apply, Fin.coe_divNat,
    Fin.coe_modNat]
  have : (k : ℕ) / n * n + (k : ℕ) % n = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  rw [this]

theorem cnt_sum (L n : ℕ) (Q : ℕ → ℕ → Bool) :
    ((List.range (L * n)).filter (fun q => Q (q / n) (q % n))).length =
      ∑ l ∈ Finset.range L, ((List.range n).filter (Q l)).length := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, List.range_add, List.filter_append, List.length_append, ih, Finset.sum_range_succ,
      List.filter_map, List.length_map]
    congr 2
    apply List.filter_congr
    intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp_apply]
    have h1 : (L * n + j) / n = L := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have h2 : (L * n + j) % n = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [h1, h2]

theorem dm {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-! ### The framed input -/

theorem getD_app_left {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

section Fr
variable (x w : List Bool)

theorem fr_len : (frame x ++ w).length = 2 * x.length + 1 + w.length := by
  simp only [frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem fr_one {i : ℕ} (h : i < x.length) : (frame x ++ w).getD i false = true := by
  simp only [frame]
  rw [getD_app_left (by simp; omega), getD_app_left (by simp; omega), getD_app_left (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h]
  rfl

theorem fr_zero : (frame x ++ w).getD x.length false = false := by
  simp only [frame]
  rw [getD_app_left (by simp), getD_app_left (by simp), getD_app_right (by simp)]
  simp

theorem fr_x {j : ℕ} (h : j < x.length) : (frame x ++ w).getD (x.length + 1 + j) false = x.getD j false := by
  simp only [frame]
  rw [getD_app_left (by simp; omega), getD_app_right (by simp)]
  simp

theorem fr_w (q : ℕ) : (frame x ++ w).getD (2 * x.length + 1 + q) false = w.getD q false := by
  simp only [frame]
  rw [getD_app_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  congr 1
  omega

theorem vm_frame : vm (frame x ++ w) = x.length := by
  unfold vm
  have hp : ∀ i ∈ List.range (frame x ++ w).length,
      ((List.range (i + 1)).all (fun j => (frame x ++ w).getD j false)) = decide (i < x.length) := by
    intro i _
    by_cases hi : i < x.length
    · simp only [hi, decide_true, List.all_eq_true, List.mem_range]
      intro j hj
      exact fr_one x w (by omega)
    · simp only [hi, decide_false]
      rw [Bool.eq_false_iff]
      intro hall
      simp only [List.all_eq_true, List.mem_range] at hall
      have := hall x.length (by omega)
      rw [fr_zero] at this
      exact Bool.false_ne_true this
  rw [List.filter_congr hp]
  exact count_lt_le (by rw [fr_len]; omega)

theorem vX_frame {p : ℕ} (h : p < x.length) : vX (frame x ++ w) p = x.getD p false := by
  unfold vX; rw [vm_frame]; exact fr_x x w h

theorem vW_frame (q : ℕ) : vW (frame x ++ w) q = w.getD q false := by
  unfold vW; rw [vm_frame]; exact fr_w x w q

end Fr

theorem exists_bits : ∀ L : List Bool, (∀ h : L ≠ [], L.getLast h = true) → ∃ t : ℕ, t.bits = L
  | [], _ => ⟨0, by simp⟩
  | b :: L, h => by
    by_cases hL : L = []
    · subst hL
      have hb : b = true := by simpa using h (by simp)
      subst hb
      exact ⟨1, by decide⟩
    · obtain ⟨t, ht⟩ := exists_bits L (fun h' => by
        have := h (by simp)
        rwa [List.getLast_cons hL] at this)
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hL (by simpa using ht.symm)
      exact ⟨Nat.bit b t, by rw [Nat.bits_append_bit t b (fun h0 => absurd h0 ht0), ht]⟩

end G43
