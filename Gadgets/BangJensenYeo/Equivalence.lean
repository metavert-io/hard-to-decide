/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.BangJensenYeo.Forward

/-! # Both directions on the digraph's own vertex type -/

namespace Gadgets

section Fwd2
variable {Φ : Inst} {τ : Fin Φ.numVars → Bool}

theorem uw_reach (b : Bool) (v : Fin (kk Φ)) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ v) (wv Φ v) := by
  by_cases ht : tk Φ τ v = b
  · by_cases hn : (occK Φ v).Nonempty
    · obtain ⟨hm1, hm2⟩ := max_occK Φ hn
      obtain ⟨-, h2⟩ := chain_reach (τ := τ) b _ ((occK Φ v).max' hn) rfl (by rw [hm1]; exact ht)
      rw [hm1] at h2
      have hw : (wout Φ (exit Φ ((occK Φ v).max' hn), true)).1 = wv Φ v := by
        simp [exit, gv, wout, occOf_JR, hm2, hm1]
      have ha := fadj (τ := τ) b (exit Φ ((occK Φ v).max' hn), true) (by rw [fpaint_exit, hm1]; exact ht)
        (by rw [hw]; simp [exit, gv, wv])
      rw [hw] at ha
      exact h2.trans ha.reachable
    · have hw : (wout Φ (uv Φ v, false)).1 = wv Φ v := by simp [uv, wout, hn]
      have ha := fadj (τ := τ) b (uv Φ v, false) (by simp [uv, fpaint, ht]) (by rw [hw]; simp [uv, wv])
      rw [hw] at ha
      exact ha.reachable
  · have hw : (wout Φ (uv Φ v, true)).1 = wv Φ v := rfl
    have hp : fpaint Φ τ (uv Φ v, true) = b := by
      show (!tk Φ τ v) = b
      cases hb : tk Φ τ v <;> cases b <;> simp_all
    have ha := fadj (τ := τ) b (uv Φ v, true) hp (by rw [hw]; simp [uv, wv])
    rw [hw] at ha
    exact ha.reachable

theorem ring_step (b : Bool) (v : Fin (kk Φ)) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ v) (uv Φ (v + 1)) := by
  cases b
  · have h1 := uw_reach (τ := τ) false (v + 1)
    have hw : (wout Φ (wv Φ (v + 1), true)).1 = uv Φ v := by simp [wv, wout, uv]
    have ha := fadj (τ := τ) false (wv Φ (v + 1), true) (by simp [wv, fpaint]) (by rw [hw]; simp [wv, uv])
    rw [hw] at ha
    exact (h1.trans ha.reachable).symm
  · have h1 := uw_reach (τ := τ) true v
    have hw : (wout Φ (wv Φ v, false)).1 = uv Φ (v + 1) := rfl
    have ha := fadj (τ := τ) true (wv Φ v, false) (by simp [wv, fpaint]) (by rw [hw]; simp [wv, uv])
    rw [hw] at ha
    exact h1.trans ha.reachable

theorem u_reach (b : Bool) : ∀ (n : ℕ) (hn : n < kk Φ),
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ 0) (uv Φ ⟨n, hn⟩) := by
  intro n
  induction n with
  | zero => intro _; exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    intro hn
    have h := (ih (by omega)).trans (ring_step (τ := τ) b ⟨n, by omega⟩)
    have he : (⟨n, by omega⟩ : Fin (kk Φ)) + 1 = ⟨n + 1, hn⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt hn]
    rwa [he] at h

end Fwd2

/-- A not-all-equal assignment gives a decomposition of the port table `wireV Φ`. -/
theorem feasible_dec (Φ : Inst) (h : Φ.Feasible) : DecV (wireV Φ) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨fpaint Φ τ, f_out Φ τ, f_in Φ τ, fun b => ?_⟩
  have hu : ∀ v : Fin (kk Φ), (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ 0) (uv Φ v) :=
    fun v => u_reach b v.val v.2
  have hall : ∀ x, (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ 0) x := by
    rintro (v | v | ⟨j, l, r⟩)
    · exact hu v
    · exact (hu v).trans (uw_reach b v)
    · have hnae : ¬ (ge Φ τ j 0 = ge Φ τ j 1 ∧ ge Φ τ j 1 = ge Φ τ j 2) := by
        have hc := hτ (Φ.clauses.get j) (List.get_mem _ j)
        unfold ge
        rw [tk_vk, tk_vk, tk_vk, var_occOf, var_occOf, var_occOf]
        simpa using hc
      obtain ⟨r', hr', hw⟩ := gF2 (ge Φ τ j) hnae b (l, r)
      have h1 := walk_reach (G := cGraph (wireV Φ) (fpaint Φ τ) b) (fun x => gv Φ j x.1 x.2)
        (ge Φ τ j) b (fun x y h => gadj b j x.1 x.2 y h) 18 _ _ hw
      have h2 := (chain_reach (τ := τ) b _ (occOf Φ j r') rfl hr').1
      have he : entry Φ (occOf Φ j r') = gv Φ j 0 r' := by simp [entry, occJ_of, occR_of]
      rw [he] at h2
      exact (hu _).trans (h2.trans h1)
  intro x y
  exact (hall x).symm.trans (hall y)

/-- **Bang-Jensen and Yeo's reduction, in port-table form**: the digraph of `Φ` splits into two
arc-disjoint Hamiltonian cycles (`DecV`) iff `Φ` is not-all-equal satisfiable. -/
theorem dec_iff (Φ : Inst) : DecV (wireV Φ) ↔ Φ.Feasible := ⟨dec_feasible Φ, feasible_dec Φ⟩

end Gadgets
