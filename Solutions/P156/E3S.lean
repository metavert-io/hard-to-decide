/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.E3K

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Vertices
  OMA.R_mo_156324_R1.Loopless OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.expandedGraph
  OMA.R_mo_156324_R1.expansion OMA.R_mo_156324_R1.vertexIndex from OMAReductions.R_mo_156324_R1

/-! # Step H3: correctness of the expansion machine -/

namespace P156
open OMA.S_mo_156324

theorem ptE_symm_val (n : ℕ) (p : Fin n × Bool) : ((ptE n).symm p).val = p.1.val * 2 + p.2.toNat := rfl

theorem ptE_fst (n : ℕ) (p : Fin (2 * n)) : (ptE n p).1.val = p.val / 2 := rfl

theorem vdiv {n : ℕ} (hn : 0 < n) (p : Fin n × Bool) (a : Bool) :
    (p.1.val * 2 + p.2.toNat + 2 * n * a.toNat) / (2 * n) = a.toNat := by
  have hp : p.1.val * 2 + p.2.toNat < 2 * n := ((ptE n).symm p).2
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]

theorem vmod {n : ℕ} (p : Fin n × Bool) (a : Bool) :
    (p.1.val * 2 + p.2.toNat + 2 * n * a.toNat) % (2 * n) = p.1.val * 2 + p.2.toNat := by
  have hp : p.1.val * 2 + p.2.toNat < 2 * n := ((ptE n).symm p).2
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

theorem phalf {n : ℕ} (p : Fin n × Bool) : (p.1.val * 2 + p.2.toNat) / 2 = p.1.val := by
  have := Bool.toNat_le p.2
  omega

/-- On the encoding of a loopless port table on `n ≥ 3` vertices, the machine writes the adjacency
matrix of the reduction's square expansion. -/
theorem xexp_enc {n : ℕ} (hn : 3 ≤ n) (w : RWire n) (hw : OMA.R_mo_156324_R1.Loopless w) :
    xexp (OMA.R_mo_156324_R1.encodeWire w) = encodeGraph (OMA.R_mo_156324_R1.expandedGraph w) := by
  set x := OMA.R_mo_156324_R1.encodeWire w with hx
  have hlen : x.length = 2 * n * (2 * n) := length_encodeWire w
  have hN : xN x = 2 * n := by unfold xN; rw [hlen, Nat.sqrt_eq]
  have hM : ∀ p q : Fin (2 * n), xM x p.val q.val = decide (w (ptE n p) = ptE n q) := by
    intro p q
    unfold xM
    rw [hN]
    exact encodeWire_getD w p q
  have hM' : ∀ p q : Fin n × Bool,
      xM x (p.1.val * 2 + p.2.toNat) (q.1.val * 2 + q.2.toNat) = decide (w p = q) := by
    intro p q
    have := hM ((ptE n).symm p) ((ptE n).symm q)
    rwa [ptE_symm_val, ptE_symm_val, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have hvalid : xvalid x = true := by
    simp only [xvalid, hN, hlen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨trivial, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩
    · intro p hp
      unfold xrowc
      rw [hN, cnt_fin, Finset.card_eq_one]
      refine ⟨(ptE n).symm (w (ptE n ⟨p, hp⟩)), ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [show xM x p q.val = decide (w (ptE n ⟨p, hp⟩) = ptE n q) from hM ⟨p, hp⟩ q, decide_eq_true_iff,
        Equiv.eq_symm_apply, eq_comm]
    · intro q hq
      unfold xcolc
      rw [hN, cnt_fin, Finset.card_eq_one]
      refine ⟨(ptE n).symm (w.symm (ptE n ⟨q, hq⟩)), ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [show xM x p.val q = decide (w (ptE n p) = ptE n ⟨q, hq⟩) from hM p ⟨q, hq⟩, decide_eq_true_iff,
        Equiv.eq_symm_apply, Equiv.eq_symm_apply]
    · intro p hp q hq
      by_cases h : w (ptE n ⟨p, hp⟩) = ptE n ⟨q, hq⟩
      · right
        intro hpq
        apply hw (ptE n ⟨p, hp⟩)
        rw [h]
        apply Fin.ext
        rw [ptE_fst, ptE_fst]
        exact hpq.symm
      · left
        rw [show xM x p q = decide (w (ptE n ⟨p, hp⟩) = ptE n ⟨q, hq⟩) from hM ⟨p, hp⟩ ⟨q, hq⟩]
        exact decide_eq_false h
  rw [xexp, if_pos hvalid, hN]
  have h4 : 2 * (2 * n) = 4 * n := by ring
  rw [h4]
  apply mat_ext (n := 4 * n) (by simp only [List.length_map, List.length_range]) (length_encodeGraph _)
  intro I J hI hJ
  have hlt : I * (4 * n) + J < 4 * n * (4 * n) := by nlinarith
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
    List.getElem_map, List.getElem_range, (dm hJ).1, (dm hJ).2]
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans ?_ (encodeGraph_getD (OMA.R_mo_156324_R1.expandedGraph w) ⟨I, hI⟩ ⟨J, hJ⟩).symm
  obtain ⟨⟨a, p⟩, hIe⟩ := (OMA.R_mo_156324_R1.vertexIndex n).surjective ⟨I, hI⟩
  obtain ⟨⟨b, q⟩, hJe⟩ := (OMA.R_mo_156324_R1.vertexIndex n).surjective ⟨J, hJ⟩
  rw [← hIe, ← hJe, expanded_adj]
  have hIv : I = p.1.val * 2 + p.2.toNat + 2 * n * a.toNat := by
    have := congrArg Fin.val hIe
    rw [vertexIndex_val] at this
    exact this.symm
  have hJv : J = q.1.val * 2 + q.2.toNat + 2 * n * b.toNat := by
    have := congrArg Fin.val hJe
    rw [vertexIndex_val] at this
    exact this.symm
  rw [hIv, hJv]
  unfold xbit
  rw [hN, vdiv (by omega), vdiv (by omega), vmod, vmod, phalf, phalf, hM', hM']
  cases a <;> cases b <;> simp [OMA.R_mo_156324_R1.expansion, Fin.val_inj]

/-- A string the machine accepts as valid is the encoding of a loopless port table on at least three
vertices. -/
theorem xvalid_sound {x : List Bool} (h : xvalid x = true) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ w : RWire n, OMA.R_mo_156324_R1.Loopless w ∧ OMA.R_mo_156324_R1.encodeWire w = x := by
  simp only [xvalid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hsq, hev⟩, h6⟩, hrow⟩, hcol⟩, hloop⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, xN x = 2 * n := ⟨xN x / 2, by omega⟩
  rw [hn] at hsq hev h6 hrow hcol hloop
  have hrow' : ∀ p : Fin (2 * n), ∃ q, q < 2 * n ∧ xM x p.val q = true ∧
      ∀ q', q' < 2 * n → xM x p.val q' = true → q' = q := by
    intro p
    have := hrow p.val p.2
    unfold xrowc at this
    rw [hn] at this
    exact one_of_count this
  have hcol' : ∀ q : Fin (2 * n), ∃ p, p < 2 * n ∧ xM x p q.val = true ∧
      ∀ p', p' < 2 * n → xM x p' q.val = true → p' = p := by
    intro q
    have := hcol q.val q.2
    unfold xcolc at this
    rw [hn] at this
    exact one_of_count this
  choose σv hσlt hσM hσu using hrow'
  let σ : Fin (2 * n) → Fin (2 * n) := fun p => ⟨σv p, hσlt p⟩
  have hσinj : Function.Injective σ := by
    intro r r' hrr
    have h1 : σv r = σv r' := congrArg Fin.val hrr
    obtain ⟨c, _, _, hcu⟩ := hcol' (σ r)
    have e1 := hcu r.val r.2 (hσM r)
    have e2 := hcu r'.val r'.2 (by
      show xM x r'.val (σv r) = true
      rw [h1]
      exact hσM r')
    exact Fin.ext (e1.trans e2.symm)
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  let S : Equiv.Perm (Fin (2 * n)) := Equiv.ofBijective σ hσbij
  let w : RWire n := ((ptE n).symm.trans S).trans (ptE n)
  have hwp : ∀ p : Fin (2 * n), w (ptE n p) = ptE n (σ p) := by
    intro p
    show ptE n (S ((ptE n).symm (ptE n p))) = ptE n (σ p)
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨n, by omega, w, ?_, ?_⟩
  · intro p
    obtain ⟨k, rfl⟩ := (ptE n).surjective p
    rw [hwp]
    intro heq
    have h1 : σv k / 2 = k.val / 2 := by
      have := congrArg Fin.val heq
      rwa [ptE_fst, ptE_fst] at this
    rcases hloop k.val k.2 (σv k) (hσlt k) with h | h
    · rw [hσM k] at h
      exact Bool.noConfusion h
    · exact h h1.symm
  · apply mat_ext (n := 2 * n) (length_encodeWire w) hsq.symm
    intro p q hp hq
    have e1 := encodeWire_getD w ⟨p, hp⟩ ⟨q, hq⟩
    rw [show (OMA.R_mo_156324_R1.encodeWire w).getD (p * (2 * n) + q) false =
      decide (w (ptE n ⟨p, hp⟩) = ptE n ⟨q, hq⟩) from e1, hwp]
    have e2 : x.getD (p * (2 * n) + q) false = xM x p q := by
      unfold xM
      rw [hn]
    rw [e2]
    by_cases hq' : q = σv ⟨p, hp⟩
    · subst hq'
      rw [hσM ⟨p, hp⟩]
      exact decide_eq_true rfl
    · have hf : xM x p q = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        exact hq' (hσu ⟨p, hp⟩ q hq hc)
      rw [hf]
      apply decide_eq_false
      intro he
      exact hq' (congrArg Fin.val ((ptE n).injective he)).symm

end P156
