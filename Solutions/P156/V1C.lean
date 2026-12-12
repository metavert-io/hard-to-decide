/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.V1S

/-! # Step H1: completeness of the verifier, and membership in NP -/

namespace P156
open OMA.S_mo_156324 Computability Turing

/-- Completeness: every cycle permutation graph `x` has a witness of length at most `|x|` that the
verifier accepts. -/
theorem vfy_complete {x : List Bool} (hx : Recognition x) :
    ∃ w : List Bool, w.length ≤ x.length ∧ vfy (encodePair (x, w)) = true := by
  obtain ⟨n, G, rfl, -, hcub, m, hm3, e, he⟩ := hx
  have hnm : 2 * m = n := by
    have := Fintype.card_congr e
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  let φ : Fin 2 × Fin m ≃ Fin n := finProdFinEquiv.trans (finCongr hnm)
  let τ : Fin n ≃ Fin n := φ.symm.trans e
  let w : List Bool := Digraph.encodeFinDigraph ⟨n, ⟨fun r u => τ r = u⟩⟩
  have hwl : w.length = n * n := Digraph.length_encodeFinDigraph _
  have hwP : ∀ r u : Fin n, w.getD (r.val * n + u.val) false = true ↔ τ r = u :=
    fun r u => Digraph.encodeFinDigraph_getD_eq_true_iff ⟨n, ⟨fun r u => τ r = u⟩⟩ r u
  refine ⟨w, by rw [hwl, length_encodeGraph], ?_⟩
  rw [encodePair_eq]
  have hxl : (encodeGraph G).length = n * n := length_encodeGraph G
  set x := encodeGraph G with hxdef
  set S := frame x ++ w with hS
  have hvm : vm S = n * n := by rw [hS, vm_frame, hxl]
  have hvn : vn S = n := by unfold vn; rw [hvm, Nat.sqrt_eq]
  have hA : ∀ i j : Fin n, vA S n i.val j.val = true ↔ G.Adj i j := by
    intro i j
    unfold vA
    rw [hS, vX_frame x w (by rw [hxl]; nlinarith [i.2, j.2])]
    exact encodeGraph_getD G i j
  have hP : ∀ r u : Fin n, vP S n r.val u.val = true ↔ τ r = u := by
    intro r u
    unfold vP
    rw [hS, vW_frame]
    exact hwP r u
  simp only [vfy, hvn, hvm, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [symOK, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro i hi j hj
    apply Bool.eq_iff_iff.mpr
    rw [hA ⟨i, hi⟩ ⟨j, hj⟩, hA ⟨j, hj⟩ ⟨i, hi⟩]
    exact G.adj_comm _ _
  · simp only [diagOK, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro i hi
    rw [Bool.eq_false_iff]
    intro h
    exact G.irrefl ((hA ⟨i, hi⟩ ⟨i, hi⟩).mp h)
  · simp only [degOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro v hv
    have h1 : G.neighborSet ⟨v, hv⟩ =
        ↑(Finset.univ.filter (fun j : Fin n => vA S n v j.val = true)) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact (hA ⟨v, hv⟩ j).symm
    have h2 := hcub ⟨v, hv⟩
    rw [h1, Set.ncard_coe_finset] at h2
    exact (cnt_fin n (fun j => vA S n v j)).trans h2
  · simp only [rowOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro r hr
    unfold rowc
    rw [cnt_fin, Finset.card_eq_one]
    refine ⟨τ ⟨r, hr⟩, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hP ⟨r, hr⟩ u]
    exact eq_comm
  · simp only [colOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro u hu
    unfold colc
    rw [cnt_fin, Finset.card_eq_one]
    refine ⟨τ.symm ⟨u, hu⟩, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hP r ⟨u, hu⟩, Equiv.eq_symm_apply]
  · simp only [cycOK, List.all_eq_true, List.mem_range]
    intro a ha b hb
    have hn : 0 < n := by omega
    have hm2 : n / 2 = m := by omega
    unfold pairOK
    rw [hm2]
    by_cases hg : (vP S n (a / n) (a % n) && vP S n (b / n) (b % n) && decide (a / n / m = b / n / m)) = true
    · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      let r : Fin n := ⟨a / n, Nat.div_lt_of_lt_mul ha⟩
      let u : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩
      let s : Fin n := ⟨b / n, Nat.div_lt_of_lt_mul hb⟩
      let v : Fin n := ⟨b % n, Nat.mod_lt _ hn⟩
      have hτr : τ r = u := (hP r u).mp h1
      have hτs : τ s = v := (hP s v).mp h2
      have hr1 : (φ.symm r).1 = (φ.symm s).1 := by
        apply Fin.ext
        simp only [φ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply,
          Fin.coe_divNat, Fin.val_cast]
        exact h3
      have hr2 : ((φ.symm r).2 : ℕ) = a / n % m := by
        simp only [φ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply,
          Fin.coe_modNat, Fin.val_cast]
        rfl
      have hs2 : ((φ.symm s).2 : ℕ) = b / n % m := by
        simp only [φ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply,
          Fin.coe_modNat, Fin.val_cast]
        rfl
      have key : G.Adj (τ r) (τ s) ↔ (SimpleGraph.cycleGraph m).Adj (φ.symm r).2 (φ.symm s).2 := by
        have ht1 : τ r = e ((φ.symm r).1, (φ.symm r).2) := rfl
        have ht2 : τ s = e ((φ.symm r).1, (φ.symm s).2) := by
          rw [hr1]
          rfl
        rw [ht1, ht2]
        exact he _ _ _
      apply Bool.eq_iff_iff.mpr
      rw [show a % n = u.val from rfl, show b % n = v.val from rfl, hA u v, ← hτr, ← hτs, key, ← cyc_iff hm3,
        hr2, hs2]
    · simp only [Bool.not_eq_true] at hg
      simp [hg]

end P156
