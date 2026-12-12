/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M6

/-!
# mo-314508, part 7: the verifier is correct
-/

namespace MO314508

open Computability Turing SimpleGraph

theorem head_facts {x w : List Bool} (h : headOK (OMA.S_mo_314508.encodePair (x, w)) = true) :
    vm (OMA.S_mo_314508.encodePair (x, w)) = x.length ∧ w.length = 3 * x.length ∧
      vn (OMA.S_mo_314508.encodePair (x, w)) * vn (OMA.S_mo_314508.encodePair (x, w)) = x.length := by
  set S := OMA.S_mo_314508.encodePair (x, w) with hSdef
  simp only [headOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hlen, hpre⟩, hz⟩, hsq⟩ := h
  have hm : vm S = x.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := pair_one x w hlt
      rw [← hSdef] at this
      rw [this] at hz; exact Bool.noConfusion hz
    · have h1 := hpre x.length hgt
      have h2 := pair_zero x w
      rw [← hSdef] at h2
      rw [h1] at h2; exact Bool.noConfusion h2
  have hl := pair_len x w
  rw [← hSdef] at hl
  refine ⟨hm, by omega, by rw [hsq, hm]⟩

theorem vX_pair {x w : List Bool} {a b : ℕ}
    (hm : vm (OMA.S_mo_314508.encodePair (x, w)) = x.length)
    (hab : a * vn (OMA.S_mo_314508.encodePair (x, w)) + b < x.length) :
    vX (OMA.S_mo_314508.encodePair (x, w)) a b = x.getD (a * vn (OMA.S_mo_314508.encodePair (x, w)) + b) false := by
  unfold vX
  rw [hm, show x.length + 1 + a * vn (OMA.S_mo_314508.encodePair (x, w)) + b =
    x.length + 1 + (a * vn (OMA.S_mo_314508.encodePair (x, w)) + b) by omega]
  exact pair_x x w hab

theorem vW_pair {x w : List Bool} (t : ℕ) (hm : vm (OMA.S_mo_314508.encodePair (x, w)) = x.length) :
    vW (OMA.S_mo_314508.encodePair (x, w)) t = w.getD t false := by
  unfold vW
  rw [hm]
  exact pair_w x w t

/-- Soundness of the verifier. -/
theorem vfy_sound {x w : List Bool} (h : vfy (OMA.S_mo_314508.encodePair (x, w)) = true) :
    OMA.S_mo_314508.NearlyEqualCyclePair x := by
  set S := OMA.S_mo_314508.encodePair (x, w) with hSdef
  simp only [vfy, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hhead, hgraph⟩, hlen⟩, hr0⟩, hi0⟩, ha0⟩, hr1⟩, hi1⟩, ha1⟩ := h
  obtain ⟨hm, hw, hsq⟩ := head_facts hhead
  rw [← hSdef] at hsq
  set n := vn S with hn
  simp only [graphOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hgraph
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => vX S a.1 b.1 = true
      symm := ⟨fun a b h => by rw [← (hgraph a.1 a.2).1 b.1 b.2]; exact h⟩
      loopless := ⟨fun a h => by
        change vX S a.1 a.1 = true at h
        rw [(hgraph a.1 a.2).2] at h; exact Bool.noConfusion h⟩ }
  have hG : OMA.S_mo_314508.encodeGraph G = x := by
    refine List.ext_getElem (by rw [length_encodeGraph]; omega) fun k hk1 hk2 => ?_
    rw [length_encodeGraph] at hk1
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hk1; omega
      · exact h0
    let a : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk1⟩
    let b : Fin n := ⟨k % n, Nat.mod_lt k hpos⟩
    have hmul : a.1 * n + b.1 = k := by
      simp only [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod k n
    have hget := Digraph.encodeFinDigraph_getElem (asDigraph G) a b
    simp only [asDigraph, hmul] at hget
    simp only [encodeGraph_eq, asDigraph]
    rw [hget]
    have hx : x[k] = x.getD k false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]; rfl
    rw [hx, ← hmul, ← vX_pair hm (by rw [hmul]; omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl
  refine ⟨n, G, hG, ?_⟩
  simp only [lenOK, Bool.and_eq_true, decide_eq_true_eq] at hlen
  rw [has_iff]
  have cyc : ∀ c : ℕ, rowsOK S c = true → injOK S c = true → adjOK S c = true →
      cycleGraph (vL S + c) ⊑ G := by
    intro c hr hi ha
    simp only [rowsOK, injOK, adjOK, List.all_eq_true, List.any_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at hr hi ha
    refine cyc_of_checks (by omega) G (fun r v => vY S c r v) (fun a b => vX S a b)
      (fun a b h => h) (fun r hr' => hr r hr') ?_ ?_
    · intro r hr' r' hr'' v hv h1 h2
      rcases hi r hr' r' hr'' v hv with (h | h) | h
      · rw [h1] at h; exact Bool.noConfusion h
      · rw [h2] at h; exact Bool.noConfusion h
      · exact h
    · intro r hr' a ha' b hb h1 h2
      rcases ha r hr' a ha' b hb with (h | h) | h
      · rw [h1] at h; exact Bool.noConfusion h
      · rw [h2] at h; exact Bool.noConfusion h
      · exact h
  exact ⟨vL S, hlen.1, by simpa using cyc 0 hr0 hi0 ha0, cyc 1 hr1 hi1 ha1⟩

end MO314508
