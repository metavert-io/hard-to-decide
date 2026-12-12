/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M2

/-!
# mo-314508, part 3: the reduction from directed Hamiltonicity and its correctness
-/

namespace MO314508

open SimpleGraph Computability

/-- The digraph with the same adjacency as `G`. -/
abbrev asDigraph {N : ℕ} (G : SimpleGraph (Fin N)) : Digraph.FinDigraph := ⟨N, ⟨G.Adj⟩⟩

theorem encodeGraph_eq {N : ℕ} (G : SimpleGraph (Fin N)) :
    OMA.S_mo_314508.encodeGraph G = Digraph.encodeFinDigraph (asDigraph G) := rfl

theorem length_encodeGraph {N : ℕ} (G : SimpleGraph (Fin N)) :
    (OMA.S_mo_314508.encodeGraph G).length = N * N := by
  rw [encodeGraph_eq, Digraph.length_encodeFinDigraph]

theorem nearly_encodeGraph_iff {N : ℕ} (G : SimpleGraph (Fin N)) :
    OMA.S_mo_314508.NearlyEqualCyclePair (OMA.S_mo_314508.encodeGraph G) ↔
      OMA.S_mo_314508.HasNearlyEqualCyclePair G := by
  constructor
  · rintro ⟨m, G', hG', hhas⟩
    rw [encodeGraph_eq, encodeGraph_eq] at hG'
    have h := Digraph.encodeFinDigraph_injective hG'
    simp only [asDigraph, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have h3 : (⟨G'.Adj⟩ : Digraph (Fin m)) = ⟨G.Adj⟩ := eq_of_heq h2
    have h4 : G' = G := by
      ext a b
      have := congrArg Digraph.Adj h3
      exact iff_of_eq (congrFun (congrFun this a) b)
    subst h4
    exact hhas
  · intro h
    exact ⟨N, G, rfl, h⟩

/-! ### Completeness: Hamiltonian digraphs give cycles of lengths `4n` and `4n+1` -/

/-- If the digraph `D` is Hamiltonian and its arcs are arcs of `A`, the gadget contains a cycle of
length `4n` (in the 4-split). -/
theorem complete_B {n : ℕ} (hn : 2 ≤ n) (D : Digraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v (hu : u < n) (hv : v < n), D.Adj ⟨u, hu⟩ ⟨v, hv⟩ → A u v)
    (hH : D.IsHamiltonian) : cycleGraph (4 * n) ⊑ gGraph n A := by
  rw [Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)] at hH
  obtain ⟨e0, he0⟩ := hH
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e0
  have he : ∀ i : Fin n, D.Adj (e i) (e ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hstep := he0 (finCongr (Fintype.card_fin n).symm i)
    have hmod : (((finCongr (Fintype.card_fin n).symm i).1 + 1) % Fintype.card (Fin n)) =
        (i.1 + 1) % n := by simp [Fintype.card_fin]
    simpa [e, hmod] using hstep
  haveI : NeZero (4 * n) := ⟨by omega⟩
  let F : Fin (4 * n) → Fin (8 * n + 1) := fun k =>
    ⟨4 * (e ⟨k.1 / 4, by omega⟩).1 + k.1 % 4, by have := (e ⟨k.1 / 4, by omega⟩).2; omega⟩
  refine isContained_of_cyclic (by omega) F ?_ ?_
  · intro a b hab
    have hv := congrArg Fin.val hab
    simp only [F] at hv
    have hr : a.1 % 4 = b.1 % 4 := by omega
    have hq : (e ⟨a.1 / 4, by omega⟩).1 = (e ⟨b.1 / 4, by omega⟩).1 := by omega
    have := congrArg Fin.val (e.injective (Fin.ext hq))
    simp only at this
    exact Fin.ext (by omega)
  · intro k
    have hval : (k + 1).1 = (k.1 + 1) % (4 * n) := by
      rw [Fin.val_add, fin_one_val (by omega)]
    change gAdj n A (F k).1 (F (k + 1)).1
    simp only [F, hval]
    have heq_lt := (e ⟨k.1 / 4, by omega⟩).2
    by_cases hr : k.1 % 4 = 3
    · -- cross edge along an arc
      have hq1 : (k.1 + 1) % (4 * n) / 4 = (k.1 / 4 + 1) % n := by
        by_cases hlt : k.1 + 1 < 4 * n
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have : k.1 + 1 = 4 * n := by omega
          rw [this, Nat.mod_self, show k.1 / 4 + 1 = n by omega, Nat.mod_self]
      have hr1 : (k.1 + 1) % (4 * n) % 4 = 0 := by
        by_cases hlt : k.1 + 1 < 4 * n
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : k.1 + 1 = 4 * n := by omega
          rw [this, Nat.mod_self]
      have hfin : (⟨(k.1 + 1) % (4 * n) / 4, by have := Nat.mod_lt (k.1 + 1) (show 4 * n > 0 by omega); omega⟩ : Fin n) =
          ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hq1
      rw [hfin, hr1]
      have hne : e ⟨k.1 / 4, by omega⟩ ≠ e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        intro h
        have := congrArg Fin.val (e.injective h)
        simp only at this
        by_cases hlt : k.1 / 4 + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [show k.1 / 4 + 1 = n by omega, Nat.mod_self] at this; omega
      have hadjD := he ⟨k.1 / 4, by omega⟩
      have hne' := Fin.val_ne_of_ne hne
      have hlt2 := (e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩).2
      refine ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega, Or.inl ⟨by omega, by omega, ?_⟩⟩)⟩
      have h1 : (4 * (e ⟨k.1 / 4, by omega⟩).1 + k.1 % 4) / 4 = (e ⟨k.1 / 4, by omega⟩).1 := by omega
      have h2 : (4 * (e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩).1 + 0) / 4 =
          (e ⟨(k.1 / 4 + 1) % n, Nat.mod_lt _ (by omega)⟩).1 := by omega
      rw [h1, h2]
      exact hA _ _ _ _ hadjD
    · -- step inside a block
      have hlt : k.1 + 1 < 4 * n := by
        have := k.2
        by_contra h
        have : k.1 = 4 * n - 1 := by omega
        omega
      have hq1 : (k.1 + 1) % (4 * n) / 4 = k.1 / 4 := by rw [Nat.mod_eq_of_lt hlt]; omega
      have hfin : (⟨(k.1 + 1) % (4 * n) / 4, by have := Nat.mod_lt (k.1 + 1) (show 4 * n > 0 by omega); omega⟩ : Fin n) =
          ⟨k.1 / 4, by omega⟩ := Fin.ext hq1
      rw [hfin, Nat.mod_eq_of_lt hlt]
      refine ⟨by omega, Or.inl ⟨by omega, by omega, by omega, Or.inl (by omega)⟩⟩

/-- The gadget contains the added cycle, of length `4n + 1`. -/
theorem complete_C {n : ℕ} (hn : 1 ≤ n) (A : ℕ → ℕ → Prop) :
    cycleGraph (4 * n + 1) ⊑ gGraph n A := by
  let F : Fin (4 * n + 1) → Fin (8 * n + 1) := fun k => ⟨4 * n + k.1, by omega⟩
  refine isContained_of_cyclic (by omega) F (fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [F] at this; omega)) fun k => ?_
  change gAdj n A (F k).1 (F (k + 1)).1
  have hval : (k + 1).1 = (k.1 + 1) % (4 * n + 1) := by
    rw [Fin.val_add, fin_one_val (by omega)]
  simp only [F, hval]
  by_cases hlt : k.1 + 1 < 4 * n + 1
  · rw [Nat.mod_eq_of_lt hlt]
    exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩)⟩
  · have : k.1 + 1 = 4 * n + 1 := by omega
    rw [this, Nat.mod_self]
    exact ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)⟩

/-! ### The gadget equivalence -/

/-- **The gadget equivalence**: for `n ≥ 3`, the gadget of a digraph `D` (with arc relation `A`) has two
cycles whose lengths differ by one iff `D` is Hamiltonian. -/
theorem gadget_iff {n : ℕ} (hn : 3 ≤ n) (D : Digraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v (hu : u < n) (hv : v < n), A u v ↔ D.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    OMA.S_mo_314508.HasNearlyEqualCyclePair (gGraph n A) ↔ D.IsHamiltonian := by
  rw [has_iff]
  constructor
  · rintro ⟨L, hL, h1, h2⟩
    haveI : NeZero L := ⟨by omega⟩
    obtain ⟨F₁, hF₁, hadj₁⟩ := cyclic_of_isContained (by omega) h1
    obtain ⟨F₂, hF₂, hadj₂⟩ := cyclic_of_isContained (by omega) h2
    let f₁ : Fin L → ℕ := fun i => (F₁ i).1
    let f₂ : Fin (L + 1) → ℕ := fun i => (F₂ i).1
    have hi₁ : Function.Injective f₁ := fun a b h => hF₁ (Fin.ext h)
    have hi₂ : Function.Injective f₂ := fun a b h => hF₂ (Fin.ext h)
    have ha₁ : ∀ i, gAdj n A (f₁ i) (f₁ (i + 1)) := hadj₁
    have ha₂ : ∀ i, gAdj n A (f₂ i) (f₂ (i + 1)) := hadj₂
    have side : ∀ {M : ℕ} [NeZero M] (f : Fin M → ℕ), (∀ i, gAdj n A (f i) (f (i + 1))) →
        (∀ i, f i < 4 * n) ∨ (∀ i, 4 * n ≤ f i) := by
      intro M _ f hf
      by_cases h0 : f 0 < 4 * n
      · exact Or.inl (cyc_stays f _ (gAdj n A) (fun x y h hx => gAdj_lt h hx) hf h0)
      · exact Or.inr (cyc_stays f _ (gAdj n A) (fun x y h hx => gAdj_ge h hx) hf (by omega))
    rcases side f₁ ha₁ with hB₁ | hC₁ <;> rcases side f₂ ha₂ with hB₂ | hC₂
    · have e1 := cyc_even f₁ ha₁ hB₁
      have e2 := cyc_even f₂ ha₂ hB₂
      omega
    · have hL4 : L + 1 = 4 * n + 1 := cyc_C (by omega) f₂ hi₂ ha₂ hC₂
      have hLeq : L = 4 * n := by omega
      subst hLeq
      exact sound_split (by omega) D A (fun u v hu hv h => (hA u v hu hv).mp h) f₁ hi₁ ha₁ hB₁
    · have hL4 : L = 4 * n + 1 := cyc_C hL f₁ hi₁ ha₁ hC₁
      have := cyc_le f₂ hi₂ hB₂
      omega
    · have hL4 : L = 4 * n + 1 := cyc_C hL f₁ hi₁ ha₁ hC₁
      have hL5 : L + 1 = 4 * n + 1 := cyc_C (by omega) f₂ hi₂ ha₂ hC₂
      omega
  · intro hH
    exact ⟨4 * n, by omega, complete_B (by omega) D A (fun u v hu hv h => (hA u v hu hv).mpr h) hH,
      complete_C (by omega) A⟩

/-! ### The reduction map -/

/-- Arc predicate read from the adjacency bits. -/
def arcs (I : Digraph.FinDigraph) (u v : ℕ) : Prop :=
  (Digraph.encodeFinDigraph I).getD (u * I.1 + v) false = true

/-- The reduction: the gadget for `I` when it has at least three vertices, else the empty graph. -/
noncomputable def reduceMap (I : Digraph.FinDigraph) : List Bool :=
  if 3 ≤ I.1 then OMA.S_mo_314508.encodeGraph (gGraph I.1 (arcs I)) else []

/-- The reduction is correct: a finite digraph has a directed Hamiltonian cycle and at least three
vertices iff its image under `reduceMap` is a YES instance of NEARLY-EQUAL-CYCLE-PAIR. -/
theorem reduceMap_correct (I : Digraph.FinDigraph) :
    I ∈ directedHamiltonianMinThreeLanguage ↔ OMA.S_mo_314508.NearlyEqualCyclePair (reduceMap I) := by
  rw [mem_directedHamiltonianMinThreeLanguage_iff, reduceMap]
  by_cases h3 : 3 ≤ I.1
  · rw [if_pos h3, nearly_encodeGraph_iff, gadget_iff h3 I.2 (arcs I)]
    · exact ⟨fun h => h.2, fun h => ⟨h3, h⟩⟩
    · intro u v hu hv
      exact Digraph.encodeFinDigraph_getD_eq_true_iff I ⟨u, hu⟩ ⟨v, hv⟩
  · rw [if_neg h3]
    refine ⟨fun h => absurd h.1 h3, fun h => ?_⟩
    obtain ⟨m, G, hG, u, v, c, d, hc, _⟩ := h
    have hlen := congrArg List.length hG
    rw [length_encodeGraph] at hlen
    simp only [List.length_nil, Nat.mul_eq_zero, or_self] at hlen
    subst hlen
    exact u.elim0

end MO314508
