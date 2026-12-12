/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.V1K

/-! # Step H1: soundness of the verifier -/

namespace P156
open OMA.S_mo_156324

/-- A cubic graph whose vertices split into two induced cycles is connected. -/
theorem connected_of_partition {n m : ℕ} (hm : 3 ≤ m) (G : SimpleGraph (Fin n))
    (hcub : ∀ v, (G.neighborSet v).ncard = 3) (e : Fin 2 × Fin m ≃ Fin n)
    (he : ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j) : G.Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hhalf : ∀ (b : Fin 2) (i j : Fin (k + 2)), G.Reachable (e (b, i)) (e (b, j)) := by
    intro b i j
    let f : SimpleGraph.cycleGraph (k + 2) →g G := ⟨fun l => e (b, l), fun h => (he b _ _).mpr h⟩
    exact SimpleGraph.Reachable.map f (SimpleGraph.cycleGraph_preconnected i j)
  have hcross : ∃ j : Fin (k + 2), G.Adj (e (0, 0)) (e (1, j)) := by
    by_contra hno
    have hsub : G.neighborSet (e (0, 0)) ⊆ {e (0, 0 - 1), e (0, 0 + 1)} := by
      intro y hy
      rw [SimpleGraph.mem_neighborSet] at hy
      obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective y
      have hb : b = 0 := by
        by_contra hb1
        have hb' : b = 1 := by
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h | h
          · exact absurd h hb1
          · exact h
        subst hb'
        exact hno ⟨j, hy⟩
      subst hb
      have hj : j ∈ (SimpleGraph.cycleGraph (k + 2)).neighborSet 0 := (he 0 0 j).mp hy
      rw [SimpleGraph.cycleGraph_neighborSet] at hj
      rcases hj with h | h
      · rw [h]; exact Or.inl rfl
      · rw [Set.mem_singleton_iff.mp h]; exact Or.inr rfl
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hcub] at h1
    have h2 := Set.ncard_insert_le (e (0, 0 - 1)) {e (0, 0 + 1)}
    rw [Set.ncard_singleton] at h2
    omega
  obtain ⟨j0, hj0⟩ := hcross
  have hroot : ∀ y, G.Reachable (e (0, 0)) y := by
    intro y
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective y
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h | h
    · subst h; exact hhalf 0 0 i
    · subst h; exact hj0.reachable.trans (hhalf 1 j0 i)
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hroot u).symm.trans (hroot v), ⟨e (0, 0)⟩⟩

/-- Soundness: if the verifier accepts `encodePair (x, w)`, then `x` encodes a cycle permutation graph. -/
theorem vfy_sound {x w : List Bool} (h : vfy (encodePair (x, w)) = true) : Recognition x := by
  rw [encodePair_eq] at h
  have hvm : vm (frame x ++ w) = x.length := vm_frame x w
  simp only [vfy, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsq, hev⟩, h6⟩, hsym⟩, hdiag⟩, hdeg⟩, hrow⟩, hcol⟩, hcyc⟩ := h
  generalize hn : vn (frame x ++ w) = n at hsq hev h6 hsym hdiag hdeg hrow hcol hcyc
  have hxl : x.length = n * n := by rw [← hvm, hsq]
  have hA : ∀ i j, i < n → j < n → vA (frame x ++ w) n i j = x.getD (i * n + j) false := by
    intro i j hi hj
    unfold vA
    exact vX_frame x w (by rw [hxl]; nlinarith)
  simp only [symOK, diagOK, degOK, rowOK, colOK, cycOK, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at hsym hdiag hdeg hrow hcol hcyc
  set S := frame x ++ w with hS
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => vA S n i.val j.val = true
      symm := ⟨fun i j h => by rw [hsym j.val j.2 i.val i.2]; exact h⟩
      loopless := ⟨fun i h => by rw [hdiag i.val i.2] at h; exact Bool.false_ne_true h⟩ }
  have hGadj : ∀ i j : Fin n, G.Adj i j ↔ vA S n i.val j.val = true := fun _ _ => Iff.rfl
  have henc : encodeGraph G = x := by
    apply mat_ext (length_encodeGraph G) hxl
    intro i j hi hj
    rw [← hA i j hi hj]
    exact Bool.eq_iff_iff.mpr ((encodeGraph_getD G ⟨i, hi⟩ ⟨j, hj⟩).trans (hGadj _ _))
  have hcub : ∀ v : Fin n, (G.neighborSet v).ncard = 3 := by
    intro v
    have h1 : G.neighborSet v = ↑(Finset.univ.filter (fun j : Fin n => vA S n v.val j.val = true)) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact hGadj v j
    rw [h1, Set.ncard_coe_finset]
    exact (cnt_fin n (fun j => vA S n v.val j)).symm.trans (hdeg v.val v.2)
  have hrow' : ∀ r : Fin n, ∃ u, u < n ∧ vP S n r.val u = true ∧
      ∀ u', u' < n → vP S n r.val u' = true → u' = u := fun r => one_of_count (hrow r.val r.2)
  have hcol' : ∀ u : Fin n, ∃ r, r < n ∧ vP S n r u.val = true ∧
      ∀ r', r' < n → vP S n r' u.val = true → r' = r := fun u => one_of_count (hcol u.val u.2)
  choose σv hσlt hσP hσu using hrow'
  let σ : Fin n → Fin n := fun r => ⟨σv r, hσlt r⟩
  have hσinj : Function.Injective σ := by
    intro r r' hrr
    have h1 : σv r = σv r' := congrArg Fin.val hrr
    obtain ⟨c, _, _, hcu⟩ := hcol' (σ r)
    have e1 := hcu r.val r.2 (hσP r)
    have e2 := hcu r'.val r'.2 (by
      show vP S n r'.val (σv r) = true
      rw [h1]; exact hσP r')
    exact Fin.ext (e1.trans e2.symm)
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  have hnm : 2 * (n / 2) = n := by omega
  have hm3 : 3 ≤ n / 2 := by omega
  let φ : Fin 2 × Fin (n / 2) ≃ Fin n := finProdFinEquiv.trans (finCongr hnm)
  let e : Fin 2 × Fin (n / 2) ≃ Fin n := φ.trans (Equiv.ofBijective σ hσbij)
  have hφ : ∀ (b : Fin 2) (i : Fin (n / 2)), (φ (b, i)).val = i.val + n / 2 * b.val := fun _ _ => rfl
  have hpos : ∀ (b : Fin 2) (i : Fin (n / 2)),
      (φ (b, i)).val / (n / 2) = b.val ∧ (φ (b, i)).val % (n / 2) = i.val := by
    intro b i
    rw [hφ]
    constructor
    · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  have hadj : ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph (n / 2)).Adj i j := by
    intro b i j
    rw [← cyc_iff hm3, hGadj]
    have hu : (e (b, i)).val = σv (φ (b, i)) := rfl
    have hv : (e (b, j)).val = σv (φ (b, j)) := rfl
    rw [hu, hv]
    have ha : (φ (b, i)).val * n + σv (φ (b, i)) < n * n := by
      nlinarith [(φ (b, i)).2, hσlt (φ (b, i))]
    have hb : (φ (b, j)).val * n + σv (φ (b, j)) < n * n := by
      nlinarith [(φ (b, j)).2, hσlt (φ (b, j))]
    have hp := hcyc _ ha _ hb
    obtain ⟨d1, m1⟩ := dm (i := (φ (b, i)).val) (hσlt (φ (b, i)))
    obtain ⟨d2, m2⟩ := dm (i := (φ (b, j)).val) (hσlt (φ (b, j)))
    unfold pairOK at hp
    rw [d1, m1, d2, m2, hσP, hσP, (hpos b i).1, (hpos b j).1, (hpos b i).2, (hpos b j).2] at hp
    simp only [decide_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at hp
    rw [hp]
  exact ⟨n, G, henc, connected_of_partition hm3 G hcub e hadj, hcub, n / 2, hm3, e, hadj⟩

end P156
