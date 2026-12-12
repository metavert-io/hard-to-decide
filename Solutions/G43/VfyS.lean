/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.VfyK

/-! # Verifier correctness, part 1: decoding and soundness -/

namespace G43
open OMA.S_mo_43679

theorem frame_getD (L : List Bool) (i : ℕ) : (frame L).getD i false =
    if i < L.length then true else if i = L.length then false else L.getD (i - L.length - 1) false := by
  unfold frame
  by_cases h1 : i < L.length
  · rw [if_pos h1, getD_app_left (by simp; omega), getD_app_left (by simp; omega),
      List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h1]
    rfl
  · rw [if_neg h1]
    by_cases h2 : i = L.length
    · subst h2; rw [if_pos rfl, getD_app_left (by simp), getD_app_right (by simp)]; simp
    · rw [if_neg h2, getD_app_right (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      congr 1

section S
variable {x w : List Bool}

theorem hdr_facts {n : ℕ} (h : hdrOK (frame x ++ w) n = true) :
    (∀ i < va n, x.getD i false = true) ∧ x.getD (va n) false = false ∧
    (∀ i < va n, x.getD (va n + 1 + i) false = n.bits.getD i false) ∧ vT n ≤ x.length := by
  simp only [hdrOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [vm_frame] at h4
  have hT : vT n = 2 * va n + 1 + n * n := rfl
  refine ⟨fun i hi => ?_, ?_, fun i hi => ?_, h4⟩
  · rw [← vX_frame x w (by omega)]; exact h1 i hi
  · rw [← vX_frame x w (by omega)]; exact h2
  · rw [← vX_frame x w (by omega)]; exact h3 i hi

theorem take_frame {n : ℕ} (h : hdrOK (frame x ++ w) n = true) : x.take (vo n) = frame n.bits := by
  obtain ⟨h1, h2, h3, h4⟩ := hdr_facts h
  have hT : vT n = 2 * va n + 1 + n * n := rfl
  have ho : vo n = 2 * va n + 1 := rfl
  have ha : va n = n.bits.length := rfl
  have hlen : (frame n.bits).length = 2 * va n + 1 := by
    simp only [frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  apply List.ext_getElem
  · rw [List.length_take, hlen]; omega
  · intro i hi1 hi2
    rw [List.getElem_take, ← List.getD_eq_getElem _ false, ← List.getD_eq_getElem _ false hi2, frame_getD]
    rw [← ha]
    by_cases hia : i < va n
    · rw [if_pos hia]; exact h1 i hia
    · rw [if_neg hia]
      by_cases hib : i = va n
      · rw [if_pos hib, hib]; exact h2
      · rw [if_neg hib]
        have := h3 (i - va n - 1) (by rw [hlen] at hi2; omega)
        rw [show va n + 1 + (i - va n - 1) = i by omega] at this
        exact this

/-- The edge set read from the matrix. -/
def vE (S : List Bool) (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => vM S n e.1 e.2 = true)

theorem mat_x {n : ℕ} (h : hdrOK (frame x ++ w) n = true) :
    (x.drop (vo n)).take (n * n) = (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
      decide ((i, j) ∈ vE (frame x ++ w) n)).flatten := by
  obtain ⟨-, -, -, h4⟩ := hdr_facts h
  have hT : vT n = vo n + n * n := rfl
  rw [mat_eq n _ (fun i j => vM (frame x ++ w) n i j) (fun i j => by simp [vE])]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]; omega
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk2
    rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    have hkk : k / n * n + k % n = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    unfold vM
    rw [Nat.add_assoc, hkk, vX_frame x w (by omega), List.getD_eq_getElem _ false (by omega)]

theorem rest_bits {n : ℕ} (h : hdrOK (frame x ++ w) n = true) (ht : tailOK (frame x ++ w) n = true) :
    ∃ t : ℕ, t.bits = x.drop (vT n) := by
  obtain ⟨-, -, -, h4⟩ := hdr_facts h
  apply exists_bits
  intro hne
  simp only [tailOK, Bool.or_eq_true, decide_eq_true_eq, vm_frame] at ht
  rcases ht with ht | ht
  · exact absurd (List.drop_eq_nil_of_le (by omega)) hne
  · have hT1 : 1 ≤ vT n := by unfold vT vo; omega
    rw [List.getLast_drop, List.getLast_eq_getElem]
    rw [vX_frame x w (by omega), List.getD_eq_getElem _ false (by omega)] at ht
    exact ht

theorem x_eq {n t : ℕ} (h : hdrOK (frame x ++ w) n = true) (ht : t.bits = x.drop (vT n)) :
    x = encode n (vE (frame x ++ w) n) t := by
  unfold encode
  rw [← take_frame h, ← mat_x h, ht]
  have hT : vT n = vo n + n * n := rfl
  rw [hT, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem cubic_vE {n : ℕ} (h : cubOK (frame x ++ w) n = true) : cubic (vE (frame x ++ w) n) := by
  simp only [cubOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e he => ?_, fun v => ?_⟩
  · simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases h1 e.1 e.1.isLt e.2 e.2.isLt with h | h
    · rw [he] at h; exact absurd h (by decide)
    · exact h
  · rw [← h2 v v.isLt, degc, cnt_pair]
    congr 1
    ext e
    simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and, dm e.2.isLt, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]

/-- The label classes. -/
def fib (S : List Bool) (n l : ℕ) : Finset (Edge n) :=
  (vE S n).filter (fun e => vlab S n (e.1.val * n + e.2.val) = l)

theorem fibc_card (S : List Bool) (n l : ℕ) : fibc S n l = (fib S n l).card := by
  rw [fibc, cnt_pair]
  congr 1
  ext e
  simp only [fib, vE, Finset.mem_filter, Finset.mem_univ, true_and, dm e.2.isLt, Bool.and_eq_true,
    decide_eq_true_eq]

theorem incP_iff (S : List Bool) (n l : ℕ) (v : Fin n) :
    incP S n l v.val = true ↔ v ∈ incidentVertices (fib S n l) := by
  simp only [incP, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    incidentVertices, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, ⟨hM, hl⟩, hv⟩
    have hq : k / n < n := Nat.div_lt_of_lt_mul hk
    have hr : k % n < n := Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at hk
      · exact h0)
    have hkk : k / n * n + k % n = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    have hmem : ((⟨k / n, hq⟩ : Fin n), (⟨k % n, hr⟩ : Fin n)) ∈ fib S n l := by
      simp only [fib, vE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hM, by rw [hkk]; exact hl⟩
    rcases hv with hv | hv
    · exact Or.inl ⟨_, hmem, Fin.ext hv⟩
    · exact Or.inr ⟨_, hmem, Fin.ext hv⟩
  · have key : ∀ e ∈ fib S n l, ∃ k < n * n, (vM S n (k / n) (k % n) = true ∧ vlab S n k = l) ∧
        k / n = e.1.val ∧ k % n = e.2.val := by
      intro e he
      simp only [fib, vE, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨e.1.val * n + e.2.val, ?_, ?_, (dm e.2.isLt).1, (dm e.2.isLt).2⟩
      · have := e.1.isLt; have := e.2.isLt; nlinarith
      · rw [(dm e.2.isLt).1, (dm e.2.isLt).2]; exact he
    rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · obtain ⟨k, hk, h1, h2, -⟩ := key e he
      exact ⟨k, hk, h1, Or.inl h2⟩
    · obtain ⟨k, hk, h1, -, h3⟩ := key e he
      exact ⟨k, hk, h1, Or.inr h3⟩

theorem vsum_eq (S : List Bool) (n : ℕ) :
    vsum S n = ∑ l ∈ Finset.range (n * n + 1), (incidentVertices (fib S n l)).card := by
  rw [vsum, cnt_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [cnt_fin]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, incP_iff]

theorem vlab_le (S : List Bool) (n k : ℕ) : vlab S n k ≤ n * n := by
  unfold vlab
  exact (List.length_filter_le _ _).trans (by simp)

theorem vrest_frame {n : ℕ} (h : hdrOK (frame x ++ w) n = true) : vrest (frame x ++ w) n = x.drop (vT n) := by
  obtain ⟨-, -, -, h4⟩ := hdr_facts h
  apply List.ext_getElem
  · simp [vrest, vm_frame]
  · intro i h1 h2
    simp only [vrest, vm_frame, List.length_map, List.length_range] at h1
    simp only [vrest, List.getElem_map, List.getElem_range, List.getElem_drop]
    rw [vX_frame x w (by omega), List.getD_eq_getElem _ false (by omega)]

theorem part_ok {n t : ℕ} (h : hdrOK (frame x ++ w) n = true) (ht : t.bits = x.drop (vT n))
    (hf : fibOK (frame x ++ w) n = true) (hth : thrOK (frame x ++ w) n = true) :
    admitsPartition (vE (frame x ++ w) n) t := by
  set S := frame x ++ w with hS
  simp only [fibOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hf
  have hfib : ∀ l < n * n + 1, (fib S n l).Nonempty → (fib S n l).card = 3 := by
    intro l hl hne
    rcases hf l hl with h0 | h3
    · rw [fibc_card] at h0
      exact absurd (Finset.card_eq_zero.mp h0) hne.ne_empty
    · rwa [fibc_card] at h3
  let I := (Finset.range (n * n + 1)).filter (fun l => (fib S n l).Nonempty)
  have hinj : Set.InjOn (fib S n) I := by
    intro l hl l' hl' heq
    simp only [I, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hl hl'
    obtain ⟨e, he⟩ := hl.2
    have he' : e ∈ fib S n l' := heq ▸ he
    simp only [fib, Finset.mem_filter] at he he'
    rw [← he.2, ← he'.2]
  refine ⟨I.image (fib S n), ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    simp only [I, Finset.mem_filter, Finset.mem_range] at hl
    exact hfib l hl.1 hl.2
  · intro p hp q hq hpq
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.mp hq
    have hll : l ≠ l' := fun h => hpq (h ▸ rfl)
    unfold fib
    rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact hll (h1.symm.trans h2)
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨p, ⟨l, -, rfl⟩, he⟩
      exact (Finset.mem_filter.mp he).1
    · intro he
      refine ⟨fib S n (vlab S n (e.1.val * n + e.2.val)), ⟨vlab S n (e.1.val * n + e.2.val), ?_, rfl⟩, ?_⟩
      · simp only [I, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (vlab_le S n _), ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩⟩
      · exact Finset.mem_filter.mpr ⟨he, rfl⟩
  · rw [Finset.sum_image hinj]
    have hle : ∑ l ∈ I, (incidentVertices (fib S n l)).card ≤ vsum S n := by
      rw [vsum_eq]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine hle.trans ?_
    simp only [thrOK, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hth
    by_contra hlt
    push Not at hlt
    have := hth t hlt
    rw [vrest_frame h, ← ht, (leq_iff _ _).mpr rfl] at this
    exact this rfl

/-- Soundness of the verifier. -/
theorem vfy_sound (h : vfy (frame x ++ w) = true) : x ∈ yesInstances := by
  simp only [vfy, List.any_eq_true, List.mem_range] at h
  obtain ⟨n, -, hc⟩ := h
  simp only [chk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hh, htl⟩, hcub⟩, hfb⟩, hth⟩ := hc
  obtain ⟨t, ht⟩ := rest_bits hh htl
  exact ⟨n, vE (frame x ++ w) n, t, x_eq hh ht, cubic_vE hcub, part_ok hh ht hfb hth⟩

end S
end G43
