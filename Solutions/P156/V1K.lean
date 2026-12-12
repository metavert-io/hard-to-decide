/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.V1M

/-! # Step H1: helper lemmas (framed input, counting, matrices, cycle graphs) -/

namespace P156
open OMA.S_mo_156324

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

theorem dm {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem one_of_count {N : ℕ} {Q : ℕ → Bool} (h : ((List.range N).filter Q).length = 1) :
    ∃ u, u < N ∧ Q u = true ∧ ∀ u', u' < N → Q u' = true → u' = u := by
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h
  have hmem : u ∈ (List.range N).filter Q := by rw [hu]; simp
  rw [List.mem_filter, List.mem_range] at hmem
  refine ⟨u, hmem.1, hmem.2, fun u' hu' hq => ?_⟩
  have : u' ∈ (List.range N).filter Q := List.mem_filter.mpr ⟨List.mem_range.mpr hu', hq⟩
  rw [hu] at this
  simpa using this

/-! ### The framed input -/

theorem getD_app_left {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

/-- The unary-framed instance. -/
def frame (x : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x

theorem encodePair_eq (x w : List Bool) : encodePair (x, w) = frame x ++ w := rfl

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

/-! ### Matrices -/

theorem list_ext_getD {L L' : List Bool} (hl : L.length = L'.length)
    (h : ∀ k < L.length, L.getD k false = L'.getD k false) : L = L' := by
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem mat_ext {n : ℕ} {L L' : List Bool} (hl : L.length = n * n) (hl' : L'.length = n * n)
    (h : ∀ i j, i < n → j < n → L.getD (i * n + j) false = L'.getD (i * n + j) false) : L = L' := by
  apply list_ext_getD (hl.trans hl'.symm)
  intro k hk
  rw [hl] at hk
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hk
    · exact h0
  have hi : k / n < n := Nat.div_lt_of_lt_mul hk
  have hj : k % n < n := Nat.mod_lt _ hn
  have hk' : k / n * n + k % n = k := Nat.div_add_mod' k n
  have := h (k / n) (k % n) hi hj
  rwa [hk'] at this

theorem encodeGraph_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    encodeGraph G = Digraph.encodeFinDigraph ⟨n, ⟨G.Adj⟩⟩ := rfl

theorem length_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : (encodeGraph G).length = n * n := by
  rw [encodeGraph_eq, Digraph.length_encodeFinDigraph]

theorem encodeGraph_getD {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (encodeGraph G).getD (i.val * n + j.val) false = true ↔ G.Adj i j := by
  rw [encodeGraph_eq]
  exact Digraph.encodeFinDigraph_getD_eq_true_iff ⟨n, ⟨G.Adj⟩⟩ i j

/-! ### Cycle graphs -/

theorem cyc_iff {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    cyc m i.val j.val = true ↔ (SimpleGraph.cycleGraph m).Adj i j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  simp only [cyc, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, Fin.val_add, Fin.val_one]
  rw [Nat.add_comm 1 j.val, Nat.add_comm 1 i.val]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm

end P156
