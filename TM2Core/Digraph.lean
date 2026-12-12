/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): the polynomial-time TM2 layer.

Adapted from Google DeepMind's formal-papers (PaperLib), https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Lean v4.36.0), from the PaperLib modules
Combinatorics/Digraph/{Basic, DirectedClique, DirectedPathCycle, TournamentSemidegree} (parts)
and Computability/Complexity/DirectedHamiltonian.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0; a copy is in
LICENSES/Apache-2.0.txt).
Changes made here: flattened from the module system (module, public and expose removed); tree-shaken to
the declarations used by Cook-Levin, 3-SAT to directed Hamiltonian cycle and the polynomial-time combinator
API; comments removed, except PaperLib's docstrings of the main declarations;
a module docstring added; private declarations made public (clashing names renamed with a _PL<n> suffix);
attributes other than simp removed; ported to Lean v4.33.1 and Mathlib v4.33.1 (the proof fixes this
needed are listed in docs/toolkits.md).
-/
import Mathlib
import TM2Core.Combinators

/-!
# Finite digraphs and directed Hamiltonian cycle

* `Digraph.FinDigraph`: a digraph on `Fin n`, for some `n`; `Digraph.encodeFinDigraph`: its row-major
  adjacency matrix as a bit string.
* `Digraph.IsDirectedCycle` and `Digraph.IsHamiltonian`: directed cycles as lists of vertices, and digraphs
  with a directed cycle through every vertex.
* `Computability.directedHamiltonianLanguage` (at least two vertices) and
  `Computability.directedHamiltonianMinThreeLanguage` (at least three), the target languages of
  `TM2Core.DirectedHamiltonian`.
-/

section PLM0

section

open Finset Function Relation

namespace Digraph

section ConverseAndSymmetry

variable {V : Type*}

/-- The converse (or arc reversal) of a digraph `D`, reversing the direction of every arc. -/
def reverse (D : Digraph V) : Digraph V where Adj u v := D.Adj v u

@[simp] theorem reverse_reverse (D : Digraph V) : D.reverse.reverse = D := rfl

end ConverseAndSymmetry

end Digraph

namespace SimpleGraph

section ToDigraph

variable {V : Type*}

end ToDigraph

end SimpleGraph

namespace Digraph

section GaloisAndOrientation

variable {V : Type*}

end GaloisAndOrientation

end Digraph

namespace Digraph

section GraphOrientationBridge

variable {V : Type*}

end GraphOrientationBridge

section NeighborhoodsAndDegrees

variable {V : Type*}

end NeighborhoodsAndDegrees

end Digraph

namespace SimpleGraph

section Hakimi

variable {V : Type*} [Fintype V]

end Hakimi

end SimpleGraph

namespace Digraph

section Morphisms

variable {V W : Type*}

end Morphisms

end Digraph

end

end PLM0

section PLM4

section

open Function

namespace Digraph

section DirectedCliqueNumber

variable {V W : Type*}

end DirectedCliqueNumber

end Digraph

namespace Digraph

section FinDigraphEncoding

/-- Canonical sigma carrier of finite directed graphs on `Fin n`. -/
abbrev FinDigraph : Type := Σ n : ℕ, Digraph (Fin n)

/-- Canonical row-major $n \times n$ adjacency-matrix bit-string encoding of a finite digraph
`I = ⟨n, D⟩ : FinDigraph`. -/
noncomputable def encodeFinDigraph (I : FinDigraph) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

lemma encodeFinDigraph_def (I : FinDigraph) :
    encodeFinDigraph I =
      (let _ := Classical.decRel I.2.Adj
       (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)) :=
  rfl

@[simp] lemma length_encodeFinDigraph (I : FinDigraph) :
    (encodeFinDigraph I).length = I.1 * I.1 := by
  simp [encodeFinDigraph, List.length_flatMap, List.sum_replicate]

lemma encodeFinDigraph_index_lt (I : FinDigraph) (i j : Fin I.1) :
    i.1 * I.1 + j.1 < (encodeFinDigraph I).length := by
  rw [length_encodeFinDigraph]
  exact (Nat.add_lt_add_left j.2 (i.1 * I.1)).trans_le
    ((Nat.succ_mul i.1 I.1).symm ▸ Nat.mul_le_mul_right I.1 i.2)

theorem encodeFinDigraph_getElem (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I)[i.1 * I.1 + j.1]'(encodeFinDigraph_index_lt I i j) =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  let d := Classical.decRel I.2.Adj
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ @decide (I.2.Adj a b) (d a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          exact (Nat.add_lt_add_left j.2 (k * I.1)).trans_le
            ((Nat.succ_mul k I.1).symm ▸ Nat.mul_le_mul_right I.1 hk)) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen, Nat.add_one_mul]; omega)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have h := haux (List.finRange I.1) i.1 (by simp)
  simpa [encodeFinDigraph, f, List.getElem_map, List.getElem_finRange] using h

theorem encodeFinDigraph_getD (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  have hlt : i.1 * I.1 + j.1 < (encodeFinDigraph I).length := encodeFinDigraph_index_lt I i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    encodeFinDigraph_getElem]

theorem encodeFinDigraph_getD_eq_true_iff (I : FinDigraph) (i j : Fin I.1) :
    (encodeFinDigraph I).getD (i.1 * I.1 + j.1) false = true ↔ I.2.Adj i j := by
  rw [encodeFinDigraph_getD]
  let _ := Classical.decRel I.2.Adj
  exact decide_eq_true_iff

theorem encodeFinDigraph_injective : Function.Injective encodeFinDigraph := by
  rintro ⟨n, D⟩ ⟨m, E⟩ h
  have hlen : n * n = m * m := by
    simpa [length_encodeFinDigraph] using congrArg List.length h
  have hnm : n = m := by
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · exact absurd hlen (Nat.mul_self_lt_mul_self hlt).ne
    · rfl
    · exact absurd hlen (Nat.mul_self_lt_mul_self hgt).ne'
  subst hnm
  refine Sigma.ext rfl (heq_of_eq ?_)
  ext i j
  rw [← encodeFinDigraph_getD_eq_true_iff ⟨n, D⟩ i j,
    ← encodeFinDigraph_getD_eq_true_iff ⟨n, E⟩ i j, h]

end FinDigraphEncoding

end Digraph

end

end PLM4

section PLM28

section

open Finset

namespace Digraph

section DirectedPath

variable {V : Type*}

end DirectedPath

section DirectedCycle

variable {V : Type*}

/-- A list `C : List V` is a directed cycle in `D` if it is nonempty, duplicate-free, chained by
`D.Adj`, and has a closing arc from its last vertex back to its first vertex. -/
def IsDirectedCycle (D : Digraph V) (C : List V) : Prop :=
  ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h)

@[simp] theorem isDirectedCycle_iff {D : Digraph V} {C : List V} :
    D.IsDirectedCycle C ↔
      ∃ h : C ≠ [], C.Nodup ∧ C.IsChain D.Adj ∧ D.Adj (C.getLast h) (C.head h) := .rfl

theorem IsDirectedCycle.ne_nil {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    C ≠ [] := hC.1

theorem IsDirectedCycle.nodup {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    C.Nodup := hC.2.1

theorem IsDirectedCycle.isChain {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    C.IsChain D.Adj := hC.2.2.1

theorem IsDirectedCycle.adj_getLast_head {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    D.Adj (C.getLast hC.ne_nil) (C.head hC.ne_nil) := hC.2.2.2

theorem IsDirectedCycle.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {C : List V}
    (hC : D₁.IsDirectedCycle C) : D₂.IsDirectedCycle C :=
  ⟨hC.ne_nil, hC.nodup, hC.isChain.imp fun _ _ hadj ↦ hle hadj, hle hC.adj_getLast_head⟩

end DirectedCycle

section OneFactor

variable {V : Type*}

end OneFactor

end Digraph

end

end PLM28

section PLM31

section

open Finset Function Relation

namespace Digraph

section Hamiltonian

variable {V : Type*}

/-- A digraph `D` on an arbitrary vertex type `V` is Hamiltonian if it contains a directed cycle
`C : List V` visiting every vertex of `V`. -/
def IsHamiltonian (D : Digraph V) : Prop :=
  ∃ C : List V, D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C

theorem isHamiltonian_iff {D : Digraph V} :
    D.IsHamiltonian ↔ ∃ C : List V, D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C := .rfl

theorem IsHamiltonian.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsHamiltonian) :
    D₂.IsHamiltonian :=
  let ⟨C, hC, hmem⟩ := h
  ⟨C, hC.mono hle, hmem⟩

end Hamiltonian

section DirectedCutAndDegreeSums

variable {V : Type*}

end DirectedCutAndDegreeSums

section SemidegreeThresholds

variable {V : Type*}

end SemidegreeThresholds

section RotationalTournamentAndSharpness

section DijoinDegreesAndCuts

variable {V W : Type*}

end DijoinDegreesAndCuts

end RotationalTournamentAndSharpness

end Digraph

end

end PLM31

section PLM37

section

namespace Digraph

section Hamiltonian

variable {V : Type*}

theorem isHamiltonian_iff_exists_equiv [Fintype V] {D : Digraph V} (h2 : 2 ≤ Fintype.card V) :
    D.IsHamiltonian ↔
      ∃ e : Fin (Fintype.card V) ≃ V,
        ∀ i : Fin (Fintype.card V),
          D.Adj (e i)
            (e ⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by
  classical
  rw [isHamiltonian_iff]
  constructor
  · rintro ⟨C, hC, hmem⟩
    have hcard : C.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hC.nodup, ← Finset.card_univ]
      exact congrArg Finset.card (Finset.ext fun v ↦ by simp [hmem v])
    let f : Fin (Fintype.card V) → V := fun i ↦ C[i.1]'(by omega)
    have hinj : Function.Injective f := by
      intro i j hij
      have hmk := (List.nodup_iff_injective_getElem.mp hC.nodup)
        (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij
      exact Fin.ext (Fin.mk.inj hmk)
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
    refine ⟨Equiv.ofBijective f hbij, fun i ↦ ?_⟩
    change D.Adj (C[i.1]'(by omega)) (C[(i.1 + 1) % Fintype.card V]'(by
      have := Nat.mod_lt (i.1 + 1) (by omega : 0 < Fintype.card V); omega))
    by_cases hlt : i.1 + 1 < Fintype.card V
    · have hmod : (i.1 + 1) % Fintype.card V = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa only [hmod] using List.isChain_iff_getElem.mp hC.isChain i.1 (by omega)
    · have hi_last : i.1 = C.length - 1 := by omega
      have hmod0 : (i.1 + 1) % Fintype.card V = 0 := by
        rw [show i.1 + 1 = Fintype.card V by omega, Nat.mod_self]
      have hL : C[i.1]'(by omega) = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1
      have hH : C[(i.1 + 1) % Fintype.card V]'(by
          have := Nat.mod_lt (i.1 + 1) (by omega : 0 < Fintype.card V); omega) =
          C.head hC.ne_nil := by
        rw [List.head_eq_getElem_zero]; congr 1
      rw [hL, hH]
      exact hC.adj_getLast_head
  · rintro ⟨e, hadj⟩
    let C : List V := (List.finRange (Fintype.card V)).map e
    have hne : C ≠ [] := by
      rw [← List.length_pos_iff, List.length_map, List.length_finRange]; omega
    have hnd : C.Nodup := (List.nodup_finRange _).map e.injective
    have hchain : C.IsChain D.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [List.length_map, List.length_finRange] at hi
      simp only [C, List.getElem_map, List.getElem_finRange]
      have hlt : i + 1 < Fintype.card V := by omega
      simpa [Nat.mod_eq_of_lt hlt] using hadj ⟨i, by omega⟩
    have hlast : D.Adj (C.getLast hne) (C.head hne) := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have hlen : C.length = Fintype.card V := by simp [C]
      simp only [C, hlen, List.getElem_map, List.getElem_finRange]
      have hlast' := hadj ⟨Fintype.card V - 1, by omega⟩
      have hmod0 : (Fintype.card V - 1 + 1) % Fintype.card V = 0 := by
        rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
      simpa [hmod0] using hlast'
    refine ⟨C, isDirectedCycle_iff.mpr ⟨hne, hnd, hchain, hlast⟩, fun v ↦ ?_⟩
    simp only [C, List.mem_map, List.mem_finRange, true_and]
    exact ⟨e.symm v, e.apply_symm_apply v⟩

theorem not_isHamiltonian_bot : ¬ (⊥ : Digraph V).IsHamiltonian := by
  rintro ⟨C, hC, _⟩
  have h1 : 1 ≤ C.length := List.length_pos_iff.mpr hC.ne_nil
  by_cases h2 : 2 ≤ C.length
  · exact (List.isChain_iff_getElem.mp hC.isChain 0 (by omega) : (⊥ : Digraph V).Adj _ _)
  · exact (hC.adj_getLast_head : (⊥ : Digraph V).Adj _ _)

end Hamiltonian

end Digraph

namespace Computability

/-- Canonical Directed Hamiltonian Cycle decision language over `Digraph.FinDigraph`, requiring
at least `2` vertices (`2 ≤ I.1 ∧ I.2.IsHamiltonian`). -/
def directedHamiltonianLanguage : Set Digraph.FinDigraph :=
  {I | 2 ≤ I.1 ∧ I.2.IsHamiltonian}

@[simp] 
lemma mem_directedHamiltonianLanguage_iff {I : Digraph.FinDigraph} :
    I ∈ directedHamiltonianLanguage ↔ 2 ≤ I.1 ∧ I.2.IsHamiltonian := by rfl

/-- Directed Hamiltonian Cycle decision language restricted to finite digraphs on at least `3`
vertices (`3 ≤ I.1 ∧ I.2.IsHamiltonian`), matching simple-graph cycle conventions. -/
def directedHamiltonianMinThreeLanguage : Set Digraph.FinDigraph :=
  {I | 3 ≤ I.1 ∧ I.2.IsHamiltonian}

@[simp] 
lemma mem_directedHamiltonianMinThreeLanguage_iff {I : Digraph.FinDigraph} :
    I ∈ directedHamiltonianMinThreeLanguage ↔ 3 ≤ I.1 ∧ I.2.IsHamiltonian := by rfl

def directedTriangleFinDigraph : Digraph.FinDigraph :=
  ⟨3, ⟨fun i j ↦ j.1 = (i.1 + 1) % 3⟩⟩

def emptyThreeFinDigraph : Digraph.FinDigraph :=
  ⟨3, ⊥⟩

theorem directedTriangleFinDigraph_mem_minThree :
    directedTriangleFinDigraph ∈ directedHamiltonianMinThreeLanguage :=
  ⟨le_rfl, (Digraph.isHamiltonian_iff_exists_equiv (by decide)).mpr
    ⟨Equiv.refl (Fin 3), fun _ ↦ rfl⟩⟩

theorem emptyThreeFinDigraph_not_mem :
    emptyThreeFinDigraph ∉ directedHamiltonianLanguage :=
  fun h ↦ Digraph.not_isHamiltonian_bot (V := Fin 3) h.2

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

end LocalCombinators

end Computability

end

end PLM37
