/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): the polynomial-time TM2 layer.

Adapted from Google DeepMind's formal-papers (PaperLib), https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Lean v4.36.0), from the PaperLib modules
Computability/Complexity/DirectedHamiltonian/Construction and
Computability/Complexity/DirectedHamiltonianReduction.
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
import TM2Core.CookLevin.Reduction

/-!
# 3-SAT reduces to directed Hamiltonian cycle

`Computability.threeSATToDirectedHamiltonian` is the classical construction: a two-way ladder of vertices
for each variable, crossed in one direction or the other according to its value, and one vertex for each
clause. `threeSATToDirectedHamiltonian_mem_minThree_iff` proves it correct,
`computableInPolyTime_threeSATToDirectedHamiltonian` computes it in polynomial time, and together they give
`Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree`.
-/

section PLM47

section

namespace Computability

def clauseHasLit_PL47 (Φ : ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))

def dhcFwdStep_PL47 (Φ : ThreeSATInstance) (a b : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  decide (rowBase ≤ a) && decide (a < clBase) &&
    decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)

def dhcEdge_PL47 (Φ : ThreeSATInstance) (x y : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  let offX := x - rowBase; let offY := y - rowBase
  let jY := y - clBase; let jX := x - clBase
  (decide (x = n) && decide (y = 0)) ||
  (decide (x < n) &&
    (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
  (decide (1 ≤ y) && decide (y ≤ n) &&
    (decide (x = rowBase + (y - 1) * W) ||
      decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
  (dhcFwdStep_PL47 Φ x y || dhcFwdStep_PL47 Φ y x) ||
  (decide (clBase ≤ y) && decide (y < clBase + m) &&
    decide (rowBase ≤ x) && decide (x < clBase) &&
    ((decide (offX % W = 3 * jY + 2) && clauseHasLit_PL47 Φ jY (offX / W) true) ||
      (decide (offX % W = 3 * jY + 3) && clauseHasLit_PL47 Φ jY (offX / W) false))) ||
  (decide (clBase ≤ x) && decide (x < clBase + m) &&
    decide (rowBase ≤ y) && decide (y < clBase) &&
    ((decide (offY % W = 3 * jX + 3) && clauseHasLit_PL47 Φ jX (offY / W) true) ||
      (decide (offY % W = 3 * jX + 2) && clauseHasLit_PL47 Φ jX (offY / W) false)))

def dhcN_PL47 (Φ : ThreeSATInstance) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length

lemma dhcN_def_PL47 (Φ : ThreeSATInstance) :
    dhcN_PL47 Φ = (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := rfl

def dhcDigraph_PL47 (Φ : ThreeSATInstance) : Digraph (Fin (dhcN_PL47 Φ)) :=
  ⟨fun x y ↦ dhcEdge_PL47 Φ x.1 y.1 = true⟩

def threeSATToDirectedHamiltonianCore_PL47 (Φ : ThreeSATInstance) : Digraph.FinDigraph :=
  ⟨dhcN_PL47 Φ, dhcDigraph_PL47 Φ⟩

/-- Polynomial-time Karp reduction from canonical 3-SAT (`ThreeSATInstance`) to Directed
Hamiltonian Cycle (`Digraph.FinDigraph`), using a buffer-isolated bidirectional ladder on
`(n + 1) + n * (3 * m + 3) + m` vertices when `1 ≤ Φ.numVars` and `directedTriangleFinDigraph` /
`emptyThreeFinDigraph` when `Φ.numVars = 0`. -/
def threeSATToDirectedHamiltonian (Φ : ThreeSATInstance) : Digraph.FinDigraph :=
  if Φ.numVars = 0 then
    if Φ.clauses.isEmpty then directedTriangleFinDigraph else emptyThreeFinDigraph
  else
    let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
    let rowBase := n + 1; let clBase := rowBase + n * W
    let hasLit (j i : ℕ) (pol : Bool) : Bool :=
      (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
      (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
      (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
    let fwdStep (a b : ℕ) : Bool :=
      decide (rowBase ≤ a) && decide (a < clBase) &&
        decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)
    let edge (x y : ℕ) : Bool :=
      let offX := x - rowBase; let offY := y - rowBase
      let jY := y - clBase; let jX := x - clBase
      (decide (x = n) && decide (y = 0)) ||
      (decide (x < n) &&
        (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
      (decide (1 ≤ y) && decide (y ≤ n) &&
        (decide (x = rowBase + (y - 1) * W) ||
          decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
      (fwdStep x y || fwdStep y x) ||
      (decide (clBase ≤ y) && decide (y < clBase + m) &&
        decide (rowBase ≤ x) && decide (x < clBase) &&
        ((decide (offX % W = 3 * jY + 2) && hasLit jY (offX / W) true) ||
          (decide (offX % W = 3 * jY + 3) && hasLit jY (offX / W) false))) ||
      (decide (clBase ≤ x) && decide (x < clBase + m) &&
        decide (rowBase ≤ y) && decide (y < clBase) &&
        ((decide (offY % W = 3 * jX + 3) && hasLit jX (offY / W) true) ||
          (decide (offY % W = 3 * jX + 2) && hasLit jX (offY / W) false)))
    ⟨clBase + m, ⟨fun x y ↦ edge x.1 y.1 = true⟩⟩

lemma threeSATToDirectedHamiltonian_def (Φ : ThreeSATInstance) :
    threeSATToDirectedHamiltonian Φ =
      (if Φ.numVars = 0 then
        if Φ.clauses.isEmpty then directedTriangleFinDigraph else emptyThreeFinDigraph
      else
        let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
        let rowBase := n + 1; let clBase := rowBase + n * W
        let hasLit (j i : ℕ) (pol : Bool) : Bool :=
          (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
          (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
          (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
        let fwdStep (a b : ℕ) : Bool :=
          decide (rowBase ≤ a) && decide (a < clBase) &&
            decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)
        let edge (x y : ℕ) : Bool :=
          let offX := x - rowBase; let offY := y - rowBase
          let jY := y - clBase; let jX := x - clBase
          (decide (x = n) && decide (y = 0)) ||
          (decide (x < n) &&
            (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
          (decide (1 ≤ y) && decide (y ≤ n) &&
            (decide (x = rowBase + (y - 1) * W) ||
              decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
          (fwdStep x y || fwdStep y x) ||
          (decide (clBase ≤ y) && decide (y < clBase + m) &&
            decide (rowBase ≤ x) && decide (x < clBase) &&
            ((decide (offX % W = 3 * jY + 2) && hasLit jY (offX / W) true) ||
              (decide (offX % W = 3 * jY + 3) && hasLit jY (offX / W) false))) ||
          (decide (clBase ≤ x) && decide (x < clBase + m) &&
            decide (rowBase ≤ y) && decide (y < clBase) &&
            ((decide (offY % W = 3 * jX + 3) && hasLit jX (offY / W) true) ||
              (decide (offY % W = 3 * jX + 2) && hasLit jX (offY / W) false)))
        ⟨clBase + m, ⟨fun x y ↦ edge x.1 y.1 = true⟩⟩) := by rfl

lemma threeSATToDirectedHamiltonian_eq_core_PL47 {Φ : ThreeSATInstance} (h : 1 ≤ Φ.numVars) :
    threeSATToDirectedHamiltonian Φ = threeSATToDirectedHamiltonianCore_PL47 Φ := by
  have hne : Φ.numVars ≠ 0 := by omega
  change (if Φ.numVars = 0 then _ else threeSATToDirectedHamiltonianCore_PL47 Φ) =
    threeSATToDirectedHamiltonianCore_PL47 Φ
  simp [hne]

lemma five_le_dhcN_PL47 {Φ : ThreeSATInstance} (hn : 1 ≤ Φ.numVars) : 5 ≤ dhcN_PL47 Φ := by
  have hmul : 1 * 3 ≤ Φ.numVars * (3 * Φ.clauses.length + 3) :=
    Nat.mul_le_mul hn (by omega)
  rw [dhcN_def_PL47]; omega

def hubV_PL47 (Φ : ThreeSATInstance) (i : ℕ) (hi : i ≤ Φ.numVars := by omega) :
    Fin (dhcN_PL47 Φ) :=
  ⟨i, by rw [dhcN_def_PL47]; omega⟩

def rowV_PL47 (Φ : ThreeSATInstance) (i k : ℕ) (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3 := by omega) : Fin (dhcN_PL47 Φ) :=
  ⟨(Φ.numVars + 1) + i * (3 * Φ.clauses.length + 3) + k, by
    have h1 : (i + 1) * (3 * Φ.clauses.length + 3) ≤
        Φ.numVars * (3 * Φ.clauses.length + 3) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_one_mul] at h1
    rw [dhcN_def_PL47]; omega⟩

def clV_PL47 (Φ : ThreeSATInstance) (j : ℕ) (hj : j < Φ.clauses.length) : Fin (dhcN_PL47 Φ) :=
  ⟨(Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + j, by rw [dhcN_def_PL47]; omega⟩

lemma rowV_off_div_mod_PL47 (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) :
    let W := 3 * Φ.clauses.length + 3
    let off := (rowV_PL47 Φ i k hi hk).1 - (Φ.numVars + 1)
    off / W = i ∧ off % W = k ∧ Φ.numVars + 1 ≤ (rowV_PL47 Φ i k hi hk).1 ∧
      (rowV_PL47 Φ i k hi hk).1 < (Φ.numVars + 1) + Φ.numVars * W := by
  intro W off
  have hW : 0 < W := by omega
  have hoff : off = i * W + k := by dsimp [off, rowV_PL47, W]; omega
  have h1 : (i + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hi
  rw [Nat.add_one_mul] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, add_zero]
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · dsimp [rowV_PL47]; omega
  · dsimp [rowV_PL47, W] at h1 ⊢; omega

lemma dhc_cases (Φ : ThreeSATInstance) (x : Fin (dhcN_PL47 Φ)) :
    (∃ (i : ℕ) (hi : i ≤ Φ.numVars), x = hubV_PL47 Φ i hi) ∨
    (∃ (i k : ℕ) (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length + 3),
      x = rowV_PL47 Φ i k hi hk) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), x = clV_PL47 Φ j hj) := by
  let W := 3 * Φ.clauses.length + 3
  let rowBase := Φ.numVars + 1; let clBase := rowBase + Φ.numVars * W
  by_cases hx1 : x.1 ≤ Φ.numVars
  · exact Or.inl ⟨x.1, hx1, Fin.ext rfl⟩
  · by_cases hx2 : x.1 < clBase
    · right; left
      let off := x.1 - rowBase
      have hi : off / W < Φ.numVars :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [off, clBase, rowBase] at *; omega)
      have hk : off % W < W := Nat.mod_lt _ (by omega)
      refine ⟨off / W, off % W, hi, hk, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod off W
      rw [Nat.mul_comm] at hdm
      dsimp only [rowV_PL47, W, off, rowBase] at *; omega
    · right; right
      have hxlt : x.1 < (Φ.numVars + 1) + Φ.numVars * W + Φ.clauses.length := by
        dsimp only [W]; rw [← dhcN_def_PL47]; exact x.2
      exact ⟨x.1 - clBase, by dsimp [clBase, rowBase] at hxlt hx2 ⊢; omega,
        Fin.ext (by dsimp [clV_PL47, clBase, rowBase, W] at hx2 ⊢; omega)⟩

lemma clauseHasLit_iff_of_lt_PL47 (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool) :
    clauseHasLit_PL47 Φ j i.1 pol = true ↔
      ((Φ.clauses[j]'hj).1.1 = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1 = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1 = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp only [clauseHasLit_PL47, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
    clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj, Fin.ext_iff, or_assoc]

def chosenVar (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (j : ℕ) : ℕ :=
  if hj : j < Φ.clauses.length then
    let c := Φ.clauses[j]'hj
    if τ c.1.1 == c.1.2 then c.1.1.1
    else if τ c.2.1.1 == c.2.1.2 then c.2.1.1.1 else c.2.2.1.1
  else 0

lemma chosenVar_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) {j : ℕ} (hj : j < Φ.clauses.length) :
    ∃ (hi : chosenVar Φ τ j < Φ.numVars),
      clauseHasLit_PL47 Φ j (chosenVar Φ τ j) (τ ⟨chosenVar Φ τ j, hi⟩) = true := by
  have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
  let c := Φ.clauses[j]'hj
  by_cases h1 : τ c.1.1 = c.1.2
  · have hc : chosenVar Φ τ j = c.1.1.1 := by simp [chosenVar, hj, c, h1]
    have hi : chosenVar Φ τ j < Φ.numVars := hc ▸ c.1.1.2
    refine ⟨hi, ?_⟩
    have hfin : (⟨chosenVar Φ τ j, hi⟩ : Fin Φ.numVars) = c.1.1 := Fin.ext hc
    rw [hfin, hc]
    exact (clauseHasLit_iff_of_lt_PL47 Φ hj c.1.1 (τ c.1.1)).mpr (Or.inl ⟨rfl, h1.symm⟩)
  · by_cases h2 : τ c.2.1.1 = c.2.1.2
    · have hc : chosenVar Φ τ j = c.2.1.1.1 := by simp [chosenVar, hj, c, h1, h2]
      have hi : chosenVar Φ τ j < Φ.numVars := hc ▸ c.2.1.1.2
      refine ⟨hi, ?_⟩
      have hfin : (⟨chosenVar Φ τ j, hi⟩ : Fin Φ.numVars) = c.2.1.1 := Fin.ext hc
      rw [hfin, hc]
      exact (clauseHasLit_iff_of_lt_PL47 Φ hj c.2.1.1 (τ c.2.1.1)).mpr (Or.inr (Or.inl ⟨rfl, h2.symm⟩))
    · have h3 : τ c.2.2.1 = c.2.2.2 := hsat.elim (fun h ↦ (h1 h).elim)
        fun h ↦ h.elim (fun h ↦ (h2 h).elim) id
      have hc : chosenVar Φ τ j = c.2.2.1.1 := by simp [chosenVar, hj, c, h1, h2]
      have hi : chosenVar Φ τ j < Φ.numVars := hc ▸ c.2.2.1.2
      refine ⟨hi, ?_⟩
      have hfin : (⟨chosenVar Φ τ j, hi⟩ : Fin Φ.numVars) = c.2.2.1 := Fin.ext hc
      rw [hfin, hc]
      exact (clauseHasLit_iff_of_lt_PL47 Φ hj c.2.2.1 (τ c.2.2.1)).mpr (Or.inr (Or.inr ⟨rfl, h3.symm⟩))

lemma core_adj_iff_PL47 (Φ : ThreeSATInstance) (x y : Fin (dhcN_PL47 Φ)) :
    (dhcDigraph_PL47 Φ).Adj x y ↔ dhcEdge_PL47 Φ x.1 y.1 = true := Iff.rfl

lemma dhcEdge_true_iff_PL47 (Φ : ThreeSATInstance) (x y : ℕ) :
    dhcEdge_PL47 Φ x y = true ↔
      let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
      let rowBase := n + 1; let clBase := rowBase + n * W
      (x = n ∧ y = 0) ∨
      (x < n ∧ (y = rowBase + x * W ∨ y = rowBase + x * W + (3 * m + 2))) ∨
      (1 ≤ y ∧ y ≤ n ∧
        (x = rowBase + (y - 1) * W ∨ x = rowBase + (y - 1) * W + (3 * m + 2))) ∨
      (dhcFwdStep_PL47 Φ x y = true ∨ dhcFwdStep_PL47 Φ y x = true) ∨
      (clBase ≤ y ∧ y < clBase + m ∧ rowBase ≤ x ∧ x < clBase ∧
        (((x - rowBase) % W = 3 * (y - clBase) + 2 ∧
            clauseHasLit_PL47 Φ (y - clBase) ((x - rowBase) / W) true = true) ∨
         ((x - rowBase) % W = 3 * (y - clBase) + 3 ∧
            clauseHasLit_PL47 Φ (y - clBase) ((x - rowBase) / W) false = true))) ∨
      (clBase ≤ x ∧ x < clBase + m ∧ rowBase ≤ y ∧ y < clBase ∧
        (((y - rowBase) % W = 3 * (x - clBase) + 3 ∧
            clauseHasLit_PL47 Φ (x - clBase) ((y - rowBase) / W) true = true) ∨
         ((y - rowBase) % W = 3 * (x - clBase) + 2 ∧
            clauseHasLit_PL47 Φ (x - clBase) ((y - rowBase) / W) false = true))) := by
  simp only [dhcEdge_PL47, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

lemma adj_hub_close {Φ : ThreeSATInstance} :
    (dhcDigraph_PL47 Φ).Adj (hubV_PL47 Φ Φ.numVars) (hubV_PL47 Φ 0) := by
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; left; exact ⟨rfl, rfl⟩

lemma adj_hub_rowL {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph_PL47 Φ).Adj (hubV_PL47 Φ i) (rowV_PL47 Φ i 0 hi) := by
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; left
  exact ⟨hi, Or.inl (by dsimp [hubV_PL47, rowV_PL47])⟩

lemma adj_hub_rowR {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph_PL47 Φ).Adj (hubV_PL47 Φ i) (rowV_PL47 Φ i (3 * Φ.clauses.length + 2) hi) := by
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; left
  exact ⟨hi, Or.inr (by dsimp [hubV_PL47, rowV_PL47])⟩

lemma adj_rowL_hub {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph_PL47 Φ).Adj (rowV_PL47 Φ i 0 hi) (hubV_PL47 Φ (i + 1)) := by
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; right; left
  exact ⟨by dsimp [hubV_PL47]; omega, by dsimp [hubV_PL47]; omega,
    Or.inl (by dsimp [hubV_PL47, rowV_PL47])⟩

lemma adj_rowR_hub {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph_PL47 Φ).Adj (rowV_PL47 Φ i (3 * Φ.clauses.length + 2) hi) (hubV_PL47 Φ (i + 1)) := by
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; right; left
  exact ⟨by dsimp [hubV_PL47]; omega, by dsimp [hubV_PL47]; omega,
    Or.inr (by dsimp [hubV_PL47, rowV_PL47])⟩

lemma adj_row_succ {Φ : ThreeSATInstance} {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k + 1 < 3 * Φ.clauses.length + 3) :
    (dhcDigraph_PL47 Φ).Adj (rowV_PL47 Φ i k hi) (rowV_PL47 Φ i (k + 1) hi) := by
  rcases rowV_off_div_mod_PL47 Φ hi (k := k) (by omega) with ⟨_, hmod, hlo, hhi⟩
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; right; right; left; left
  simp only [dhcFwdStep_PL47, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlo, hhi⟩, by simpa [hmod] using hk⟩, by dsimp [rowV_PL47]; omega⟩

lemma adj_row_pred {Φ : ThreeSATInstance} {i k : ℕ} (hi : i < Φ.numVars)
    (hk1 : 1 ≤ k) (hk : k < 3 * Φ.clauses.length + 3) :
    (dhcDigraph_PL47 Φ).Adj (rowV_PL47 Φ i k hi) (rowV_PL47 Φ i (k - 1) hi) := by
  rcases rowV_off_div_mod_PL47 Φ hi (k := k - 1) (by omega) with ⟨_, hmod, hlo, hhi⟩
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; right; right; left; right
  simp only [dhcFwdStep_PL47, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlo, hhi⟩, by rw [hmod]; omega⟩, by dsimp [rowV_PL47]; omega⟩

lemma adj_row_cl {Φ : ThreeSATInstance} {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) (pol : Bool) (hlit : clauseHasLit_PL47 Φ j i pol = true) :
    (dhcDigraph_PL47 Φ).Adj
      (rowV_PL47 Φ i (3 * j + cond pol 2 3) hi (by cases pol <;> simp <;> omega)) (clV_PL47 Φ j hj) := by
  have hk : 3 * j + cond pol 2 3 < 3 * Φ.clauses.length + 3 := by cases pol <;> simp <;> omega
  rcases rowV_off_div_mod_PL47 Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; right; right; right; left
  have hjy :
      (clV_PL47 Φ j hj).1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3)) = j := by
    dsimp [clV_PL47]; omega
  refine ⟨by dsimp [clV_PL47]; omega, by dsimp [clV_PL47]; omega, hlo, hhi, ?_⟩
  cases pol <;> simp only [Bool.cond_false, Bool.cond_true] at hmod hdiv ⊢
  · right; exact ⟨by rw [hmod, hjy], by rw [hdiv, hjy]; exact hlit⟩
  · left; exact ⟨by rw [hmod, hjy], by rw [hdiv, hjy]; exact hlit⟩

lemma adj_cl_row {Φ : ThreeSATInstance} {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) (pol : Bool) (hlit : clauseHasLit_PL47 Φ j i pol = true) :
    (dhcDigraph_PL47 Φ).Adj
      (clV_PL47 Φ j hj) (rowV_PL47 Φ i (3 * j + cond pol 3 2) hi (by cases pol <;> simp <;> omega)) := by
  have hk : 3 * j + cond pol 3 2 < 3 * Φ.clauses.length + 3 := by cases pol <;> simp <;> omega
  rcases rowV_off_div_mod_PL47 Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff_PL47, dhcEdge_true_iff_PL47]; right; right; right; right; right
  have hjx :
      (clV_PL47 Φ j hj).1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3)) = j := by
    dsimp [clV_PL47]; omega
  refine ⟨by dsimp [clV_PL47]; omega, by dsimp [clV_PL47]; omega, hlo, hhi, ?_⟩
  cases pol <;> simp only [Bool.cond_false, Bool.cond_true] at hmod hdiv ⊢
  · right; exact ⟨by rw [hmod, hjx], by rw [hdiv, hjx]; exact hlit⟩
  · left; exact ⟨by rw [hmod, hjx], by rw [hdiv, hjx]; exact hlit⟩

lemma isChain_append_of_adj {α : Type*} {r : α → α → Prop} {L₁ L₂ : List α}
    {a b : α} (h₁ : L₁.IsChain r) (h₂ : L₂.IsChain r)
    (ha : L₁.getLast? = some a) (hb : L₂.head? = some b) (hab : r a b) :
    (L₁ ++ L₂).IsChain r := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
  have hx' : a = x := Option.some.inj (ha.symm.trans hx)
  have hy' : b = y := Option.some.inj (hb.symm.trans hy)
  rw [← hx', ← hy']; exact hab

def fwdSlot (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) (j : ℕ) (hj : j < Φ.clauses.length) : List (Fin (dhcN_PL47 Φ)) :=
  let s := rowV_PL47 Φ i.1 (3 * j + 1) i.2; let u := rowV_PL47 Φ i.1 (3 * j + 2) i.2
  let v := rowV_PL47 Φ i.1 (3 * j + 3) i.2
  if chosenVar Φ τ j = i.1 then [s, u, clV_PL47 Φ j hj, v] else [s, u, v]

def fwdRowSeg (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : (k : ℕ) → k ≤ Φ.clauses.length → List (Fin (dhcN_PL47 Φ))
  | 0, _ => [rowV_PL47 Φ i.1 0 i.2]
  | k + 1, hk => fwdRowSeg Φ τ i k (by omega) ++ fwdSlot Φ τ i k (by omega)

def fwdRowPath (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (dhcN_PL47 Φ)) :=
  fwdRowSeg Φ τ i Φ.clauses.length le_rfl ++
    [rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 1) i.2, rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 2) i.2]

def revSlot (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) (j : ℕ) (hj : j < Φ.clauses.length) : List (Fin (dhcN_PL47 Φ)) :=
  let s := rowV_PL47 Φ i.1 (3 * j + 1) i.2; let u := rowV_PL47 Φ i.1 (3 * j + 2) i.2
  let v := rowV_PL47 Φ i.1 (3 * j + 3) i.2
  if chosenVar Φ τ j = i.1 then [v, clV_PL47 Φ j hj, u, s] else [v, u, s]

def revRowSeg (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : (k : ℕ) → k ≤ Φ.clauses.length → List (Fin (dhcN_PL47 Φ))
  | 0, _ => [rowV_PL47 Φ i.1 0 i.2]
  | k + 1, hk => revSlot Φ τ i k (by omega) ++ revRowSeg Φ τ i k (by omega)

def revRowPath (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (dhcN_PL47 Φ)) :=
  [rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 2) i.2, rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 1) i.2] ++
    revRowSeg Φ τ i Φ.clauses.length le_rfl

def rowPath (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (dhcN_PL47 Φ)) :=
  if τ i then fwdRowPath Φ τ i else revRowPath Φ τ i

def cyclePrefix (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    (r : ℕ) → r ≤ Φ.numVars → List (Fin (dhcN_PL47 Φ))
  | 0, _ => []
  | r + 1, hr => cyclePrefix Φ τ r (by omega) ++
      (hubV_PL47 Φ r (by omega) :: rowPath Φ τ ⟨r, by omega⟩)

lemma fwdRowSeg_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) (ht : τ i = true) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      let P := fwdRowSeg Φ τ i k hk
      P ≠ [] ∧ P.head? = some (rowV_PL47 Φ i.1 0 i.2) ∧
      P.getLast? = some (rowV_PL47 Φ i.1 (3 * k) i.2 (by omega)) ∧
      P.IsChain (dhcDigraph_PL47 Φ).Adj ∧
      P.length = 1 + 3 * k +
        ((List.range k).filter (fun j ↦ decide (chosenVar Φ τ j = i.1))).length ∧
      (∀ t (ht' : t ≤ 3 * k), rowV_PL47 Φ i.1 t i.2 (by omega) ∈ P) ∧
      (∀ j (hj : j < k), chosenVar Φ τ j = i.1 → clV_PL47 Φ j (by omega) ∈ P) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨by simp [fwdRowSeg], rfl, rfl, List.isChain_singleton _, rfl,
      fun t ht0 ↦ by obtain rfl : t = 0 := by omega
                     simp [fwdRowSeg],
      fun _ hj ↦ by omega⟩
  | succ k ih =>
    intro hk; rcases ih (by omega) with ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsl_ne : fwdSlot Φ τ i k hjk ≠ [] := by dsimp [fwdSlot]; split_ifs <;> simp
    have hsl_hd : (fwdSlot Φ τ i k hjk).head? = some (rowV_PL47 Φ i.1 (3 * k + 1) i.2) := by
      dsimp [fwdSlot]; split_ifs <;> rfl
    have hsl_last : (fwdSlot Φ τ i k hjk).getLast? = some (rowV_PL47 Φ i.1 (3 * k + 3) i.2) := by
      dsimp [fwdSlot]; split_ifs <;> rfl
    have hsl_ch : (fwdSlot Φ τ i k hjk).IsChain (dhcDigraph_PL47 Φ).Adj := by
      dsimp [fwdSlot]; split_ifs with hc
      · obtain ⟨hi', hlit⟩ := chosenVar_spec Φ τ hτ hjk
        have hfin : (⟨chosenVar Φ τ k, hi'⟩ : Fin Φ.numVars) = i := Fin.ext hc
        rw [hfin, hc, ht] at hlit
        exact List.isChain_cons_cons.mpr ⟨adj_row_succ i.2 (by omega),
          List.isChain_cons_cons.mpr ⟨adj_row_cl i.2 hjk true hlit,
            List.isChain_cons_cons.mpr ⟨adj_cl_row i.2 hjk true hlit,
              List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨adj_row_succ i.2 (by omega),
          List.isChain_cons_cons.mpr ⟨adj_row_succ i.2 (by omega), List.isChain_singleton _⟩⟩
    have hsl_len : (fwdSlot Φ τ i k hjk).length = 3 + if chosenVar Φ τ k = i.1 then 1 else 0 := by
      dsimp [fwdSlot]; split_ifs <;> simp
    refine ⟨by simp [fwdRowSeg, hne], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fwdRowSeg, List.head?_append_of_ne_nil _ hne, hhd]
    · rw [fwdRowSeg, List.getLast?_append_of_ne_nil _ hsl_ne, hsl_last]
      exact congrArg some (Fin.ext (by dsimp [rowV_PL47]; omega))
    · exact isChain_append_of_adj hch hsl_ch hlast hsl_hd (adj_row_succ i.2 (by omega))
    · rw [fwdRowSeg, List.length_append, hlen, hsl_len, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      by_cases hc : chosenVar Φ τ k = i.1 <;> simp [hc] <;> omega
    · intro t ht; rw [fwdRowSeg, List.mem_append]
      by_cases ht1 : t ≤ 3 * k
      · exact Or.inl (hmemV t ht1)
      · right; have h3 : t = 3 * k + 1 ∨ t = 3 * k + 2 ∨ t = 3 * k + 3 := by omega
        dsimp [fwdSlot]; rcases h3 with rfl | rfl | rfl <;> split_ifs <;> simp
    · intro j hj hc; rw [fwdRowSeg, List.mem_append]
      by_cases hjk' : j < k
      · exact Or.inl (hmemC j hjk' hc)
      · obtain rfl : j = k := by omega
        right; dsimp [fwdSlot]; simp [hc]

lemma revRowSeg_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) (hf : τ i = false) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      let P := revRowSeg Φ τ i k hk
      P ≠ [] ∧ P.head? = some (rowV_PL47 Φ i.1 (3 * k) i.2 (by omega)) ∧
      P.getLast? = some (rowV_PL47 Φ i.1 0 i.2) ∧
      P.IsChain (dhcDigraph_PL47 Φ).Adj ∧
      P.length = 1 + 3 * k +
        ((List.range k).filter (fun j ↦ decide (chosenVar Φ τ j = i.1))).length ∧
      (∀ t (ht' : t ≤ 3 * k), rowV_PL47 Φ i.1 t i.2 (by omega) ∈ P) ∧
      (∀ j (hj : j < k), chosenVar Φ τ j = i.1 → clV_PL47 Φ j (by omega) ∈ P) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨by simp [revRowSeg], rfl, rfl, List.isChain_singleton _, rfl,
      fun t ht0 ↦ by obtain rfl : t = 0 := by omega
                     simp [revRowSeg],
      fun _ hj ↦ by omega⟩
  | succ k ih =>
    intro hk; rcases ih (by omega) with ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsl_ne : revSlot Φ τ i k hjk ≠ [] := by dsimp [revSlot]; split_ifs <;> simp
    have hsl_hd : (revSlot Φ τ i k hjk).head? = some (rowV_PL47 Φ i.1 (3 * k + 3) i.2) := by
      dsimp [revSlot]; split_ifs <;> rfl
    have hsl_last : (revSlot Φ τ i k hjk).getLast? = some (rowV_PL47 Φ i.1 (3 * k + 1) i.2) := by
      dsimp [revSlot]; split_ifs <;> rfl
    have hsl_ch : (revSlot Φ τ i k hjk).IsChain (dhcDigraph_PL47 Φ).Adj := by
      dsimp [revSlot]; split_ifs with hc
      · obtain ⟨hi', hlit⟩ := chosenVar_spec Φ τ hτ hjk
        have hfin : (⟨chosenVar Φ τ k, hi'⟩ : Fin Φ.numVars) = i := Fin.ext hc
        rw [hfin, hc, hf] at hlit
        exact List.isChain_cons_cons.mpr ⟨adj_row_cl i.2 hjk false hlit,
          List.isChain_cons_cons.mpr ⟨adj_cl_row i.2 hjk false hlit,
            List.isChain_cons_cons.mpr ⟨adj_row_pred i.2 (by omega) (by omega),
              List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨adj_row_pred i.2 (by omega) (by omega),
          List.isChain_cons_cons.mpr ⟨adj_row_pred i.2 (by omega) (by omega),
            List.isChain_singleton _⟩⟩
    have hsl_len : (revSlot Φ τ i k hjk).length = 3 + if chosenVar Φ τ k = i.1 then 1 else 0 := by
      dsimp [revSlot]; split_ifs <;> simp
    refine ⟨by simp [revRowSeg, hsl_ne], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [revRowSeg, List.head?_append_of_ne_nil _ hsl_ne, hsl_hd]
      exact congrArg some (Fin.ext (by dsimp [rowV_PL47]; omega))
    · simp [revRowSeg, List.getLast?_append_of_ne_nil _ hne, hlast]
    · exact isChain_append_of_adj hsl_ch hch hsl_last hhd (adj_row_pred i.2 (by omega) (by omega))
    · rw [revRowSeg, List.length_append, hsl_len, hlen, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      by_cases hc : chosenVar Φ τ k = i.1 <;> simp [hc] <;> omega
    · intro t ht; rw [revRowSeg, List.mem_append]
      by_cases ht1 : t ≤ 3 * k
      · exact Or.inr (hmemV t ht1)
      · left; have h3 : t = 3 * k + 1 ∨ t = 3 * k + 2 ∨ t = 3 * k + 3 := by omega
        dsimp [revSlot]; rcases h3 with rfl | rfl | rfl <;> split_ifs <;> simp
    · intro j hj hc; rw [revRowSeg, List.mem_append]
      by_cases hjk' : j < k
      · exact Or.inr (hmemC j hjk' hc)
      · obtain rfl : j = k := by omega
        left; dsimp [revSlot]; simp [hc]

lemma rowPath_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) :
    let P := rowPath Φ τ i
    P ≠ [] ∧
    (∃ u, P.head? = some u ∧ (dhcDigraph_PL47 Φ).Adj (hubV_PL47 Φ i.1) u) ∧
    (∃ v, P.getLast? = some v ∧ (dhcDigraph_PL47 Φ).Adj v (hubV_PL47 Φ (i.1 + 1))) ∧
    P.IsChain (dhcDigraph_PL47 Φ).Adj ∧
    P.length = (3 * Φ.clauses.length + 3) +
      ((List.range Φ.clauses.length).filter (fun j ↦ decide (chosenVar Φ τ j = i.1))).length ∧
    (∀ k (hk : k < 3 * Φ.clauses.length + 3), rowV_PL47 Φ i.1 k i.2 hk ∈ P) ∧
    (∀ j (hj : j < Φ.clauses.length), chosenVar Φ τ j = i.1 → clV_PL47 Φ j hj ∈ P) := by
  cases ht : τ i
  · rcases revRowSeg_spec Φ τ hτ i ht Φ.clauses.length le_rfl with
      ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    let pref := [rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 2) i.2,
      rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 1) i.2]
    have hpch : pref.IsChain (dhcDigraph_PL47 Φ).Adj :=
      List.isChain_cons_cons.mpr
        ⟨adj_row_pred i.2 (by omega) (by omega), List.isChain_singleton _⟩
    have hP : rowPath Φ τ i = pref ++ revRowSeg Φ τ i Φ.clauses.length le_rfl := by
      simp [rowPath, ht, revRowPath, pref]
    rw [hP]
    refine ⟨by simp [pref], ⟨_, rfl, adj_hub_rowR i.2⟩,
      ⟨_, by simp [List.getLast?_append_of_ne_nil _ hne, hlast], adj_rowL_hub i.2⟩,
      isChain_append_of_adj hpch hch rfl hhd (adj_row_pred i.2 (by omega) (by omega)),
      by simp [pref, hlen]; omega, fun k hk ↦ ?_, fun j hj hc ↦ ?_⟩
    · rw [List.mem_append]
      by_cases hk1 : k ≤ 3 * Φ.clauses.length
      · exact Or.inr (hmemV k hk1)
      · left; have h2 : k = 3 * Φ.clauses.length + 1 ∨ k = 3 * Φ.clauses.length + 2 := by omega
        rcases h2 with rfl | rfl <;> simp [pref]
    · exact List.mem_append_right _ (hmemC j hj hc)
  · rcases fwdRowSeg_spec Φ τ hτ i ht Φ.clauses.length le_rfl with
      ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    let tail := [rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 1) i.2,
      rowV_PL47 Φ i.1 (3 * Φ.clauses.length + 2) i.2]
    have htch : tail.IsChain (dhcDigraph_PL47 Φ).Adj :=
      List.isChain_cons_cons.mpr ⟨adj_row_succ i.2 (by omega), List.isChain_singleton _⟩
    have hP : rowPath Φ τ i = fwdRowSeg Φ τ i Φ.clauses.length le_rfl ++ tail := by
      simp [rowPath, ht, fwdRowPath, tail]
    rw [hP]
    refine ⟨by simp [tail],
      ⟨_, by simp [List.head?_append_of_ne_nil _ hne, hhd], adj_hub_rowL i.2⟩,
      ⟨_, by simp [tail], adj_rowR_hub i.2⟩,
      isChain_append_of_adj hch htch hlast rfl (adj_row_succ i.2 (by omega)),
      by simp [tail, hlen]; omega, fun k hk ↦ ?_, fun j hj hc ↦ ?_⟩
    · rw [List.mem_append]
      by_cases hk1 : k ≤ 3 * Φ.clauses.length
      · exact Or.inl (hmemV k hk1)
      · right; have h2 : k = 3 * Φ.clauses.length + 1 ∨ k = 3 * Φ.clauses.length + 2 := by omega
        rcases h2 with rfl | rfl <;> simp [tail]
    · exact List.mem_append_left _ (hmemC j hj hc)

lemma filter_lt_succ_length (f : ℕ → ℕ) (L : List ℕ) (r : ℕ) :
    (L.filter (fun j ↦ decide (f j < r + 1))).length =
      (L.filter (fun j ↦ decide (f j < r))).length +
        (L.filter (fun j ↦ decide (f j = r))).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    split_ifs <;>
    simp_all only [decide_eq_true_eq, List.length_cons] <;>
      omega

lemma cyclePrefix_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ∀ (r : ℕ) (hr : r ≤ Φ.numVars),
      let P := cyclePrefix Φ τ r hr
      (1 ≤ r → P ≠ [] ∧ P.head? = some (hubV_PL47 Φ 0) ∧
        ∃ v, P.getLast? = some v ∧ (dhcDigraph_PL47 Φ).Adj v (hubV_PL47 Φ r hr)) ∧
      P.IsChain (dhcDigraph_PL47 Φ).Adj ∧
      P.length = r + r * (3 * Φ.clauses.length + 3) +
        ((List.range Φ.clauses.length).filter (fun j ↦ decide (chosenVar Φ τ j < r))).length ∧
      (∀ i (hi : i < r), hubV_PL47 Φ i ∈ P) ∧
      (∀ i k (hi : i < r) (hk : k < 3 * Φ.clauses.length + 3),
        rowV_PL47 Φ i k (lt_of_lt_of_le hi hr) hk ∈ P) ∧
      (∀ j (hj : j < Φ.clauses.length), chosenVar Φ τ j < r → clV_PL47 Φ j hj ∈ P) := by
  intro r; induction r with
  | zero =>
    intro hr
    refine ⟨fun h ↦ by omega, List.isChain_nil, by simp [cyclePrefix],
      fun _ hi ↦ by omega, fun _ _ hi ↦ by omega, fun _ _ hj ↦ by omega⟩
  | succ r ih =>
    intro hr; rcases ih (by omega) with ⟨hpos, hch, hlen, hhub, hrow, hcl⟩
    have hrn : r < Φ.numVars := by omega
    rcases rowPath_spec Φ τ hτ ⟨r, hrn⟩ with
      ⟨hr_ne, ⟨u, hu_hd, hu_adj⟩, ⟨v, hv_last, hv_adj⟩, hr_ch, hr_len, hr_memV, hr_memC⟩
    let block := hubV_PL47 Φ r :: rowPath Φ τ ⟨r, hrn⟩
    have hb_ch : block.IsChain (dhcDigraph_PL47 Φ).Adj :=
      List.isChain_cons.mpr ⟨fun b hb ↦ (Option.some.inj (hb.symm.trans hu_hd)) ▸ hu_adj, hr_ch⟩
    have hb_last : block.getLast? = some v := by
      dsimp [block]; rw [List.getLast?_cons_of_ne_nil hr_ne]; exact hv_last
    refine ⟨fun _ ↦ ⟨by simp [cyclePrefix], ?_, v, ?_, hv_adj⟩, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hr0 : r = 0
      · subst hr0; simp [cyclePrefix]
      · rcases hpos (by omega) with ⟨hp_ne, hp_hd, _⟩
        simp [cyclePrefix, List.head?_append_of_ne_nil _ hp_ne, hp_hd]
    · rw [cyclePrefix, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hb_last
    · by_cases hr0 : r = 0
      · subst hr0; simpa [cyclePrefix] using hb_ch
      · rcases hpos (by omega) with ⟨_, _, ⟨w, hw_last, hw_adj⟩⟩
        exact isChain_append_of_adj hch hb_ch hw_last rfl hw_adj
    · dsimp only at hr_len
      have hmul : (r + 1) * (3 * Φ.clauses.length + 3) =
          r * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 3) :=
        Nat.add_one_mul _ _
      rw [cyclePrefix, List.length_append, hlen, List.length_cons, hr_len,
        filter_lt_succ_length, hmul]
      omega
    · intro i hi; rw [cyclePrefix, List.mem_append]
      by_cases hir : i < r
      · exact Or.inl (hhub i hir)
      · obtain rfl : i = r := by omega
        right; simp
    · intro i k hi hk; rw [cyclePrefix, List.mem_append]
      by_cases hir : i < r
      · exact Or.inl (hrow i k hir hk)
      · obtain rfl : i = r := by omega
        right; exact List.mem_cons_of_mem _ (hr_memV k hk)
    · intro j hj hc; rw [cyclePrefix, List.mem_append]
      by_cases hcr : chosenVar Φ τ j < r
      · exact Or.inl (hcl j hj hcr)
      · have hceq : chosenVar Φ τ j = r := by omega
        right; exact List.mem_cons_of_mem _ (hr_memC j hj hceq)

/-- Completeness of the Karp reduction: every satisfiable 3-SAT instance `Φ ∈ threeSATLanguage`
maps to a directed Hamiltonian graph on at least three vertices. -/
theorem threeSATToDirectedHamiltonian_mem_minThree_of_mem (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) :
    threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianMinThreeLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at h
  obtain ⟨τ, hτ⟩ := h
  by_cases h0 : Φ.numVars = 0
  · have hnil : Φ.clauses = [] := by
      by_contra hne
      exact absurd (Φ.clauses.head hne).1.1.2 (by omega)
    simpa [threeSATToDirectedHamiltonian, h0, hnil] using directedTriangleFinDigraph_mem_minThree
  · have hn : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero h0
    rw [threeSATToDirectedHamiltonian_eq_core_PL47 hn, mem_directedHamiltonianMinThreeLanguage_iff]
    refine ⟨by have := five_le_dhcN_PL47 hn; change 3 ≤ dhcN_PL47 Φ; omega, ?_⟩
    rcases cyclePrefix_spec Φ τ hτ Φ.numVars le_rfl with ⟨hpos, hch, hlen, hhub, hrow, hcl⟩
    rcases hpos hn with ⟨hp_ne, hp_hd, ⟨v, hv_last, hv_adj⟩⟩
    let C : List (Fin (dhcN_PL47 Φ)) := cyclePrefix Φ τ Φ.numVars le_rfl ++ [hubV_PL47 Φ Φ.numVars]
    have hC_ne : C ≠ [] := by simp [C]
    have hC_hd : C.head hC_ne = hubV_PL47 Φ 0 := by
      have h1 : C.head? = some (hubV_PL47 Φ 0) := by
        simp [C, List.head?_append_of_ne_nil _ hp_ne, hp_hd]
      rw [List.head?_eq_some_head hC_ne, Option.some.injEq] at h1; exact h1
    have hC_last : C.getLast hC_ne = hubV_PL47 Φ Φ.numVars := by simp [C]
    have hflt_all : (List.range Φ.clauses.length).filter
        (fun j ↦ decide (chosenVar Φ τ j < Φ.numVars)) = List.range Φ.clauses.length :=
      List.filter_eq_self.mpr fun j hj ↦ by
        simp only [List.mem_range] at hj; simp [(chosenVar_spec Φ τ hτ hj).1]
    have hC_len : C.length = dhcN_PL47 Φ := by
      dsimp only [C]; rw [List.length_append, hlen, hflt_all, List.length_range,
        List.length_singleton, dhcN_def_PL47]; omega
    have hC_mem : ∀ x : Fin (dhcN_PL47 Φ), x ∈ C := fun x ↦ by
      rcases dhc_cases Φ x with ⟨i, hi, rfl⟩ | ⟨i, k, hi, hk, rfl⟩ | ⟨j, hj, rfl⟩
      · by_cases hin : i = Φ.numVars
        · subst hin; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (hhub i (by omega))
      · exact List.mem_append_left _ (hrow i k hi hk)
      · exact List.mem_append_left _ (hcl j hj (chosenVar_spec Φ τ hτ hj).1)
    have hC_nd : C.Nodup := by
      let f : Fin (dhcN_PL47 Φ) → Fin (dhcN_PL47 Φ) := fun idx ↦ C[idx.1]'(by rw [hC_len]; exact idx.2)
      have hsurj : Function.Surjective f := fun x ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hC_mem x)
        exact ⟨⟨idx, by rwa [← hC_len]⟩, rfl⟩
      have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩).injective
      refine List.nodup_iff_injective_getElem.mpr fun a₁ a₂ heq ↦ ?_
      have ha := hinj (a₁ := Fin.cast hC_len a₁) (a₂ := Fin.cast hC_len a₂) heq
      exact Fin.ext (by simpa using congrArg Fin.val ha)
    refine ⟨C, Digraph.isDirectedCycle_iff.mpr ⟨hC_ne, hC_nd,
      isChain_append_of_adj hch (List.isChain_singleton _) hv_last rfl hv_adj, ?_⟩, hC_mem⟩
    change (dhcDigraph_PL47 Φ).Adj (C.getLast hC_ne) (C.head hC_ne)
    rw [hC_last, hC_hd]; exact adj_hub_close

end Computability

end

end PLM47

section PLM55

section

namespace Computability

def clauseHasLit_PL55 (Φ : ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))

def dhcFwdStep_PL55 (Φ : ThreeSATInstance) (a b : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  decide (rowBase ≤ a) && decide (a < clBase) &&
    decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)

def dhcEdge_PL55 (Φ : ThreeSATInstance) (x y : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  let offX := x - rowBase; let offY := y - rowBase
  let jY := y - clBase; let jX := x - clBase
  (decide (x = n) && decide (y = 0)) ||
  (decide (x < n) &&
    (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
  (decide (1 ≤ y) && decide (y ≤ n) &&
    (decide (x = rowBase + (y - 1) * W) ||
      decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
  (dhcFwdStep_PL55 Φ x y || dhcFwdStep_PL55 Φ y x) ||
  (decide (clBase ≤ y) && decide (y < clBase + m) &&
    decide (rowBase ≤ x) && decide (x < clBase) &&
    ((decide (offX % W = 3 * jY + 2) && clauseHasLit_PL55 Φ jY (offX / W) true) ||
      (decide (offX % W = 3 * jY + 3) && clauseHasLit_PL55 Φ jY (offX / W) false))) ||
  (decide (clBase ≤ x) && decide (x < clBase + m) &&
    decide (rowBase ≤ y) && decide (y < clBase) &&
    ((decide (offY % W = 3 * jX + 3) && clauseHasLit_PL55 Φ jX (offY / W) true) ||
      (decide (offY % W = 3 * jX + 2) && clauseHasLit_PL55 Φ jX (offY / W) false)))

def dhcN_PL55 (Φ : ThreeSATInstance) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length

lemma dhcN_def_PL55 (Φ : ThreeSATInstance) :
    dhcN_PL55 Φ = (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := rfl

def dhcDigraph_PL55 (Φ : ThreeSATInstance) : Digraph (Fin (dhcN_PL55 Φ)) :=
  ⟨fun x y ↦ dhcEdge_PL55 Φ x.1 y.1 = true⟩

def threeSATToDirectedHamiltonianCore_PL55 (Φ : ThreeSATInstance) : Digraph.FinDigraph :=
  ⟨dhcN_PL55 Φ, dhcDigraph_PL55 Φ⟩

lemma threeSATToDirectedHamiltonian_eq_core_PL55 {Φ : ThreeSATInstance} (h : 1 ≤ Φ.numVars) :
    threeSATToDirectedHamiltonian Φ = threeSATToDirectedHamiltonianCore_PL55 Φ := by
  have hne : Φ.numVars ≠ 0 := by omega
  rw [threeSATToDirectedHamiltonian_def, ite_eq_right_iff.mpr (fun h0 ↦ (hne h0).elim)]
  rfl

lemma five_le_dhcN_PL55 {Φ : ThreeSATInstance} (hn : 1 ≤ Φ.numVars) : 5 ≤ dhcN_PL55 Φ := by
  have hmul : 1 * 3 ≤ Φ.numVars * (3 * Φ.clauses.length + 3) :=
    Nat.mul_le_mul hn (by omega)
  rw [dhcN_def_PL55]; omega

def hubV_PL55 (Φ : ThreeSATInstance) (i : ℕ) (hi : i ≤ Φ.numVars := by omega) :
    Fin (dhcN_PL55 Φ) :=
  ⟨i, by rw [dhcN_def_PL55]; omega⟩

def rowV_PL55 (Φ : ThreeSATInstance) (i k : ℕ) (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3 := by omega) : Fin (dhcN_PL55 Φ) :=
  ⟨(Φ.numVars + 1) + i * (3 * Φ.clauses.length + 3) + k, by
    have h1 : (i + 1) * (3 * Φ.clauses.length + 3) ≤
        Φ.numVars * (3 * Φ.clauses.length + 3) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_one_mul] at h1
    rw [dhcN_def_PL55]; omega⟩

def clV_PL55 (Φ : ThreeSATInstance) (j : ℕ) (hj : j < Φ.clauses.length) : Fin (dhcN_PL55 Φ) :=
  ⟨(Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + j, by rw [dhcN_def_PL55]; omega⟩

lemma mul_add_eq_inj {a b c d W : ℕ} (hb : b < W) (hd : d < W)
    (h : a * W + b = c * W + d) : a = c ∧ b = d := by
  have hW : 0 < W := by omega
  have h1 := congrArg (· / W) h
  have h2 := congrArg (· % W) h
  rw [Nat.mul_comm a W, Nat.mul_comm c W, Nat.mul_add_div hW, Nat.mul_add_div hW,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd] at h1
  rw [Nat.mul_comm a W, Nat.mul_comm c W, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h2
  omega

lemma rowV_off_div_mod_PL55 (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) :
    let W := 3 * Φ.clauses.length + 3
    let off := (rowV_PL55 Φ i k hi hk).1 - (Φ.numVars + 1)
    off / W = i ∧ off % W = k ∧ Φ.numVars + 1 ≤ (rowV_PL55 Φ i k hi hk).1 ∧
      (rowV_PL55 Φ i k hi hk).1 < (Φ.numVars + 1) + Φ.numVars * W := by
  intro W off
  have hW : 0 < W := by omega
  have hoff : off = i * W + k := by dsimp [off, rowV_PL55, W]; omega
  have h1 : (i + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hi
  rw [Nat.add_one_mul] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, add_zero]
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · dsimp [rowV_PL55]; omega
  · dsimp [rowV_PL55, W] at h1 ⊢; omega

lemma clauseHasLit_iff_of_lt_PL55 (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool) :
    clauseHasLit_PL55 Φ j i.1 pol = true ↔
      ((Φ.clauses[j]'hj).1.1 = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1 = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1 = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp only [clauseHasLit_PL55, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
    clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj, Fin.ext_iff, or_assoc]

lemma satisfies_of_clauseHasLit (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) {i : Fin Φ.numVars} {τ : Fin Φ.numVars → Bool}
    (h : clauseHasLit_PL55 Φ j i.1 (τ i) = true) : (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]
  rcases (clauseHasLit_iff_of_lt_PL55 Φ hj i (τ i)).mp h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · exact Or.inl hp.symm
  · exact Or.inr (Or.inl hp.symm)
  · exact Or.inr (Or.inr hp.symm)

lemma core_adj_iff_PL55 (Φ : ThreeSATInstance) (x y : Fin (dhcN_PL55 Φ)) :
    (dhcDigraph_PL55 Φ).Adj x y ↔ dhcEdge_PL55 Φ x.1 y.1 = true := Iff.rfl

lemma dhcEdge_true_iff_PL55 (Φ : ThreeSATInstance) (x y : ℕ) :
    dhcEdge_PL55 Φ x y = true ↔
      let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
      let rowBase := n + 1; let clBase := rowBase + n * W
      (x = n ∧ y = 0) ∨
      (x < n ∧ (y = rowBase + x * W ∨ y = rowBase + x * W + (3 * m + 2))) ∨
      (1 ≤ y ∧ y ≤ n ∧
        (x = rowBase + (y - 1) * W ∨ x = rowBase + (y - 1) * W + (3 * m + 2))) ∨
      (dhcFwdStep_PL55 Φ x y = true ∨ dhcFwdStep_PL55 Φ y x = true) ∨
      (clBase ≤ y ∧ y < clBase + m ∧ rowBase ≤ x ∧ x < clBase ∧
        (((x - rowBase) % W = 3 * (y - clBase) + 2 ∧
            clauseHasLit_PL55 Φ (y - clBase) ((x - rowBase) / W) true = true) ∨
         ((x - rowBase) % W = 3 * (y - clBase) + 3 ∧
            clauseHasLit_PL55 Φ (y - clBase) ((x - rowBase) / W) false = true))) ∨
      (clBase ≤ x ∧ x < clBase + m ∧ rowBase ≤ y ∧ y < clBase ∧
        (((y - rowBase) % W = 3 * (x - clBase) + 3 ∧
            clauseHasLit_PL55 Φ (x - clBase) ((y - rowBase) / W) true = true) ∨
         ((y - rowBase) % W = 3 * (x - clBase) + 2 ∧
            clauseHasLit_PL55 Φ (x - clBase) ((y - rowBase) / W) false = true))) := by
  simp only [dhcEdge_PL55, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

lemma fwdStep_bounds {Φ : ThreeSATInstance} {a b : ℕ}
    (h : dhcFwdStep_PL55 Φ a b = true) :
    Φ.numVars + 1 ≤ a ∧ a < (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) ∧
    Φ.numVars + 1 ≤ b ∧ b < (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) := by
  simp only [dhcFwdStep_PL55, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha1, ha2⟩, hmod⟩, hb⟩
  let W := 3 * Φ.clauses.length + 3; let off := a - (Φ.numVars + 1)
  have hq : off / W < Φ.numVars :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [off, W]; omega)
  have hdm := Nat.div_add_mod off W
  rw [mul_comm] at hdm
  have hmul : (off / W + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hq
  rw [Nat.add_one_mul] at hmul
  dsimp [off, W] at hdm hmul hmod
  exact ⟨ha1, ha2, by omega, by omega⟩

lemma fwdStep_pred_of_rowV {Φ : ThreeSATInstance} {i k z : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3)
    (h : dhcFwdStep_PL55 Φ z (rowV_PL55 Φ i k hi hk).1 = true) :
    1 ≤ k ∧ z = (rowV_PL55 Φ i (k - 1) hi (by omega)).1 := by
  simp only [dhcFwdStep_PL55, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hzlo, _⟩, hmod⟩, hz1⟩
  have h1 : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    have hi0 : 1 ≤ i := Nat.pos_of_ne_zero fun hiz ↦ by
      simp only [rowV_PL55, hiz, zero_mul, add_zero] at hz1; omega
    let W := 3 * Φ.clauses.length + 3
    have hmul : i * W = (i - 1) * W + W := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, Nat.add_one_mul]
    have hsub : z - (Φ.numVars + 1) = (i - 1) * W + (W - 1) := by
      dsimp [rowV_PL55, W] at hz1 hzlo hmul ⊢; omega
    have hm : (z - (Φ.numVars + 1)) % W = W - 1 := by
      rw [hsub, Nat.mul_comm (i - 1) W, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp [W] at hm hmod; omega
  exact ⟨h1, by dsimp [rowV_PL55] at hz1 ⊢; omega⟩

lemma adj_from_hubV (Φ : ThreeSATInstance) {i : ℕ} (hi : i < Φ.numVars)
    {y : Fin (dhcN_PL55 Φ)} (h : (dhcDigraph_PL55 Φ).Adj (hubV_PL55 Φ i) y) :
    y = rowV_PL55 Φ i 0 hi ∨ y = rowV_PL55 Φ i (3 * Φ.clauses.length + 2) hi := by
  rw [core_adj_iff_PL55, dhcEdge_true_iff_PL55] at h
  rcases h with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hy1, _, hx⟩ | hfs | ⟨_, _, hxlo, _⟩ | ⟨hxlo, _⟩
  · exfalso; dsimp [hubV_PL55] at hx; omega
  · rcases hy with hy | hy
    · left; exact Fin.ext (by dsimp [hubV_PL55, rowV_PL55] at hy ⊢; omega)
    · right; exact Fin.ext (by dsimp [hubV_PL55, rowV_PL55] at hy ⊢; exact hy)
  · exfalso; dsimp [hubV_PL55] at hx; rcases hx with hx | hx <;> omega
  · exfalso; rcases hfs with hfs | hfs <;>
      obtain ⟨hlo, _, _, _⟩ := fwdStep_bounds hfs <;> dsimp [hubV_PL55] at * <;> omega
  · exfalso; dsimp [hubV_PL55] at hxlo; omega
  · exfalso; dsimp [hubV_PL55] at hxlo; omega

lemma adj_from_rowV (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) {y : Fin (dhcN_PL55 Φ)}
    (h : (dhcDigraph_PL55 Φ).Adj (rowV_PL55 Φ i k hi hk) y) :
    (y.1 = i + 1 ∧ (k = 0 ∨ k = 3 * Φ.clauses.length + 2)) ∨
    (k + 1 < 3 * Φ.clauses.length + 3 ∧ y.1 = (rowV_PL55 Φ i k hi hk).1 + 1) ∨
    (1 ≤ k ∧ y.1 + 1 = (rowV_PL55 Φ i k hi hk).1) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), y = clV_PL55 Φ j hj ∧
      ((k = 3 * j + 2 ∧ clauseHasLit_PL55 Φ j i true = true) ∨
       (k = 3 * j + 3 ∧ clauseHasLit_PL55 Φ j i false = true))) := by
  rcases rowV_off_div_mod_PL55 Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff_PL55, dhcEdge_true_iff_PL55] at h
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy1, hyn, hx⟩ | (hfs | hfs) |
      ⟨hc1, hc2, _, _, hcl⟩ | ⟨hc1, _⟩
  · exfalso; omega
  · exfalso; omega
  · left; rcases hx with hx | hx
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV_PL55] at hx; omega :
          i * (3 * Φ.clauses.length + 3) + k = (y.1 - 1) * (3 * Φ.clauses.length + 3) + 0)
        with ⟨ha, hb⟩; exact ⟨by omega, Or.inl hb⟩
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV_PL55] at hx; omega :
          i * (3 * Φ.clauses.length + 3) + k =
            (y.1 - 1) * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2))
        with ⟨ha, hb⟩; exact ⟨by omega, Or.inr hb⟩
  · simp only [dhcFwdStep_PL55, Bool.and_eq_true, decide_eq_true_eq] at hfs
    right; left; rw [hmod] at hfs; exact ⟨hfs.1.2, hfs.2⟩
  · have hpr := fwdStep_pred_of_rowV hi hk hfs
    right; right; left; exact ⟨hpr.1, by dsimp [rowV_PL55] at hpr ⊢; omega⟩
  · right; right; right
    let j := y.1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3))
    refine ⟨j, by dsimp [j]; omega, Fin.ext (by dsimp [clV_PL55, j]; omega), ?_⟩
    rw [hdiv, hmod] at hcl; exact hcl
  · exfalso; omega

lemma adj_to_rowV (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) {x : Fin (dhcN_PL55 Φ)}
    (h : (dhcDigraph_PL55 Φ).Adj x (rowV_PL55 Φ i k hi hk)) :
    (x.1 = i ∧ (k = 0 ∨ k = 3 * Φ.clauses.length + 2)) ∨
    (1 ≤ k ∧ x.1 + 1 = (rowV_PL55 Φ i k hi hk).1) ∨
    (k + 1 < 3 * Φ.clauses.length + 3 ∧ x.1 = (rowV_PL55 Φ i k hi hk).1 + 1) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), x = clV_PL55 Φ j hj ∧
      ((k = 3 * j + 3 ∧ clauseHasLit_PL55 Φ j i true = true) ∨
       (k = 3 * j + 2 ∧ clauseHasLit_PL55 Φ j i false = true))) := by
  rcases rowV_off_div_mod_PL55 Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff_PL55, dhcEdge_true_iff_PL55] at h
  rcases h with ⟨_, hy⟩ | ⟨hxn, hy⟩ | ⟨hy1, _⟩ | (hfs | hfs) |
      ⟨hc1, _⟩ | ⟨hc1, hc2, _, _, hcl⟩
  · exfalso; omega
  · left; rcases hy with hy | hy
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV_PL55] at hy; omega :
          i * (3 * Φ.clauses.length + 3) + k = x.1 * (3 * Φ.clauses.length + 3) + 0)
        with ⟨ha, hb⟩; exact ⟨ha.symm, Or.inl hb⟩
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV_PL55] at hy; omega :
          i * (3 * Φ.clauses.length + 3) + k =
            x.1 * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2))
        with ⟨ha, hb⟩; exact ⟨ha.symm, Or.inr hb⟩
  · exfalso; omega
  · have hpr := fwdStep_pred_of_rowV hi hk hfs
    right; left; exact ⟨hpr.1, by dsimp [rowV_PL55] at hpr ⊢; omega⟩
  · simp only [dhcFwdStep_PL55, Bool.and_eq_true, decide_eq_true_eq] at hfs
    right; right; left; rw [hmod] at hfs; exact ⟨hfs.1.2, hfs.2⟩
  · exfalso; omega
  · right; right; right
    let j := x.1 - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3))
    refine ⟨j, by dsimp [j]; omega, Fin.ext (by dsimp [clV_PL55, j]; omega), ?_⟩
    rw [hdiv, hmod] at hcl; exact hcl

lemma adj_to_clV (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length)
    {x : Fin (dhcN_PL55 Φ)} (h : (dhcDigraph_PL55 Φ).Adj x (clV_PL55 Φ j hj)) :
    ∃ (i : Fin Φ.numVars),
      (x = rowV_PL55 Φ i.1 (3 * j + 2) i.2 ∧ clauseHasLit_PL55 Φ j i.1 true = true) ∨
      (x = rowV_PL55 Φ i.1 (3 * j + 3) i.2 ∧ clauseHasLit_PL55 Φ j i.1 false = true) := by
  rw [core_adj_iff_PL55, dhcEdge_true_iff_PL55] at h
  rcases h with ⟨_, hy⟩ | ⟨hxn, hy⟩ | ⟨_, hyn, _⟩ | (hfs | hfs) |
      ⟨_, _, hlo, hhi, hcl⟩ | ⟨_, _, _, hyhi, _⟩
  · exfalso; dsimp [clV_PL55] at hy; omega
  · exfalso
    have hxW : x.1 * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2) <
        Φ.numVars * (3 * Φ.clauses.length + 3) := by
      have h1 := Nat.mul_le_mul_right (3 * Φ.clauses.length + 3) hxn
      rw [Nat.add_one_mul] at h1; omega
    dsimp [clV_PL55] at hy; rcases hy with hy | hy <;> omega
  · exfalso; dsimp [clV_PL55] at hyn; omega
  · exfalso; obtain ⟨_, _, _, hb⟩ := fwdStep_bounds hfs; dsimp [clV_PL55] at hb; omega
  · exfalso; obtain ⟨_, hb, _, _⟩ := fwdStep_bounds hfs; dsimp [clV_PL55] at hb; omega
  · let W := 3 * Φ.clauses.length + 3; let offX := x.1 - (Φ.numVars + 1)
    have hjy : (clV_PL55 Φ j hj).1 - ((Φ.numVars + 1) + Φ.numVars * W) = j := by
      dsimp [clV_PL55, W]; omega
    rw [hjy] at hcl
    have hi : offX / W < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [offX, W]; omega)
    have hdm : offX / W * W + offX % W = offX := by rw [mul_comm]; exact Nat.div_add_mod offX W
    dsimp only [offX, W] at hdm
    refine ⟨⟨offX / W, hi⟩, ?_⟩
    rcases hcl with ⟨hmod, hlit⟩ | ⟨hmod, hlit⟩
    · left; refine ⟨Fin.ext ?_, hlit⟩
      dsimp [rowV_PL55, offX, W]; rw [hmod] at hdm; omega
    · right; refine ⟨Fin.ext ?_, hlit⟩
      dsimp [rowV_PL55, offX, W]; rw [hmod] at hdm; omega
  · exfalso; dsimp [clV_PL55] at hyhi; omega

lemma adj_sep_out (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j ≤ Φ.clauses.length) {y : Fin (dhcN_PL55 Φ)}
    (h : (dhcDigraph_PL55 Φ).Adj (rowV_PL55 Φ i (3 * j + 1) hi) y) :
    y = rowV_PL55 Φ i (3 * j) hi ∨ y = rowV_PL55 Φ i (3 * j + 2) hi := by
  rcases adj_from_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, _, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> try omega
  · right; exact Fin.ext (by dsimp [rowV_PL55] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [rowV_PL55] at hy ⊢; omega)

lemma adj_sep_in (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j ≤ Φ.clauses.length) {x : Fin (dhcN_PL55 Φ)}
    (h : (dhcDigraph_PL55 Φ).Adj x (rowV_PL55 Φ i (3 * j + 1) hi)) :
    x = rowV_PL55 Φ i (3 * j) hi ∨ x = rowV_PL55 Φ i (3 * j + 2) hi := by
  rcases adj_to_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, _, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> try omega
  · left; exact Fin.ext (by dsimp [rowV_PL55] at hx ⊢; omega)
  · right; exact Fin.ext (by dsimp [rowV_PL55] at hx ⊢; omega)

lemma adj_u_out (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) {y : Fin (dhcN_PL55 Φ)}
    (h : (dhcDigraph_PL55 Φ).Adj (rowV_PL55 Φ i (3 * j + 2) hi) y) :
    y = rowV_PL55 Φ i (3 * j + 1) hi ∨ y = rowV_PL55 Φ i (3 * j + 3) hi ∨
      (y = clV_PL55 Φ j hj ∧ clauseHasLit_PL55 Φ j i true = true) := by
  rcases adj_from_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨j', hj', rfl, ⟨hk, hl⟩ | ⟨hk, _⟩⟩ <;> try omega
  · right; left; exact Fin.ext (by dsimp [rowV_PL55] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [rowV_PL55] at hy ⊢; omega)
  · obtain rfl : j' = j := by omega
    right; right; exact ⟨Fin.ext (by simp [clV_PL55]), hl⟩

lemma adj_v_out (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) {y : Fin (dhcN_PL55 Φ)}
    (h : (dhcDigraph_PL55 Φ).Adj (rowV_PL55 Φ i (3 * j + 3) hi) y) :
    y = rowV_PL55 Φ i (3 * j + 2) hi ∨ y = rowV_PL55 Φ i (3 * j + 4) hi ∨
      (y = clV_PL55 Φ j hj ∧ clauseHasLit_PL55 Φ j i false = true) := by
  rcases adj_from_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨j', hj', rfl, ⟨hk, _⟩ | ⟨hk, hl⟩⟩ <;> try omega
  · right; left; exact Fin.ext (by dsimp [rowV_PL55] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [rowV_PL55] at hy ⊢; omega)
  · obtain rfl : j' = j := by omega
    right; right; exact ⟨Fin.ext (by simp [clV_PL55]), hl⟩

lemma sep_forced_left {Φ : ThreeSATInstance} {σ : Equiv.Perm (Fin (dhcN_PL55 Φ))}
    (hadj : ∀ x, (dhcDigraph_PL55 Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i t : ℕ} (hi : i < Φ.numVars) (ht : t ≤ Φ.clauses.length)
    (h_in : σ.symm (rowV_PL55 Φ i (3 * t + 1) hi) ≠ rowV_PL55 Φ i (3 * t) hi)
    (h_out : σ (rowV_PL55 Φ i (3 * t + 1) hi) ≠ rowV_PL55 Φ i (3 * t) hi) : False := by
  have hs_out : σ (rowV_PL55 Φ i (3 * t + 1) hi) = rowV_PL55 Φ i (3 * t + 2) hi :=
    (adj_sep_out Φ hi ht (hadj _)).resolve_left h_out
  have hs_in : σ.symm (rowV_PL55 Φ i (3 * t + 1) hi) = rowV_PL55 Φ i (3 * t + 2) hi :=
    (adj_sep_in Φ hi ht (by simpa using hadj (σ.symm _))).resolve_left h_in
  exact hno2 _ (by rw [hs_out, ← hs_in, σ.apply_symm_apply])

lemma sep_forced_right {Φ : ThreeSATInstance} {σ : Equiv.Perm (Fin (dhcN_PL55 Φ))}
    (hadj : ∀ x, (dhcDigraph_PL55 Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i t : ℕ} (hi : i < Φ.numVars) (ht : t ≤ Φ.clauses.length)
    (h_in : σ.symm (rowV_PL55 Φ i (3 * t + 1) hi) ≠ rowV_PL55 Φ i (3 * t + 2) hi)
    (h_out : σ (rowV_PL55 Φ i (3 * t + 1) hi) ≠ rowV_PL55 Φ i (3 * t + 2) hi) : False := by
  have hs_out : σ (rowV_PL55 Φ i (3 * t + 1) hi) = rowV_PL55 Φ i (3 * t) hi :=
    (adj_sep_out Φ hi ht (hadj _)).resolve_right h_out
  have hs_in : σ.symm (rowV_PL55 Φ i (3 * t + 1) hi) = rowV_PL55 Φ i (3 * t) hi :=
    (adj_sep_in Φ hi ht (by simpa using hadj (σ.symm _))).resolve_right h_in
  exact hno2 _ (by rw [hs_out, ← hs_in, σ.apply_symm_apply])

lemma fwd_sweep (Φ : ThreeSATInstance) (σ : Equiv.Perm (Fin (dhcN_PL55 Φ)))
    (hadj : ∀ x, (dhcDigraph_PL55 Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i : ℕ} (hi : i < Φ.numVars)
    (hstart : σ (hubV_PL55 Φ i) = rowV_PL55 Φ i 0 hi) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      σ (rowV_PL55 Φ i (3 * k) hi (by omega)) = rowV_PL55 Φ i (3 * k + 1) hi (by omega) ∧
      ∀ j (hj : j < k),
        σ (rowV_PL55 Φ i (3 * j + 3) hi (by omega)) = rowV_PL55 Φ i (3 * j + 4) hi (by omega) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨?_, fun j hj ↦ by omega⟩
    have h_out : σ (rowV_PL55 Φ i 1 hi) ≠ rowV_PL55 Φ i 0 hi := fun he ↦ by
      have := congrArg Fin.val (σ.injective (he.trans hstart.symm))
      dsimp [hubV_PL55, rowV_PL55] at this; omega
    have h0 : rowV_PL55 Φ i (3 * 0) hi (by omega) = rowV_PL55 Φ i 0 hi := Fin.ext (by dsimp [rowV_PL55])
    have h1 : rowV_PL55 Φ i (3 * 0 + 1) hi (by omega) = rowV_PL55 Φ i 1 hi := Fin.ext (by dsimp [rowV_PL55])
    rw [h0, h1]
    by_contra hne
    refine sep_forced_left hadj hno2 hi (Nat.zero_le _) (fun he ↦ hne ?_) (fun he ↦ h_out ?_)
    · rw [← he, σ.apply_symm_apply]
    · exact he
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hprev, hlt⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsep : σ (rowV_PL55 Φ i (3 * k + 1) hi) = rowV_PL55 Φ i (3 * k + 2) hi :=
      (adj_sep_out Φ hi (by omega) (hadj _)).resolve_left fun hp ↦ hno2 _ (by rw [hprev, hp])
    have h3 : rowV_PL55 Φ i (3 * (k + 1)) hi (by omega) = rowV_PL55 Φ i (3 * k + 3) hi :=
      Fin.ext (by dsimp [rowV_PL55]; omega)
    have h4 : rowV_PL55 Φ i (3 * (k + 1) + 1) hi (by omega) = rowV_PL55 Φ i (3 * k + 4) hi :=
      Fin.ext (by dsimp [rowV_PL55]; omega)
    have hv_eq : σ (rowV_PL55 Φ i (3 * k + 3) hi) = rowV_PL55 Φ i (3 * k + 4) hi := by
      rcases adj_u_out Φ hi hjk (hadj _) with hs | hv | ⟨hc, _⟩
      · exact (hno2 _ (by rw [hsep, hs])).elim
      · rcases adj_v_out Φ hi hjk (hadj _) with hu | hnext | ⟨hcl, _⟩
        · exact (hno2 _ (by rw [hv, hu])).elim
        · exact hnext
        · exfalso
          refine sep_forced_left hadj hno2 hi (by omega : k + 1 ≤ Φ.clauses.length)
            (fun he ↦ ?_) (fun he ↦ ?_)
          · rw [h4, h3] at he
            have h1 : clV_PL55 Φ k hjk = rowV_PL55 Φ i (3 * k + 4) hi := by
              rw [← hcl, ← he, σ.apply_symm_apply]
            have hlt :=
              (rowV_off_div_mod_PL55 Φ hi (by omega : 3 * k + 4 < 3 * Φ.clauses.length + 3)).2.2.2
            have h2 := congrArg Fin.val h1; dsimp [clV_PL55] at h2; omega
          · rw [h4, h3] at he
            have h2 := congrArg Fin.val (σ.injective (he.trans hv.symm))
            dsimp [rowV_PL55] at h2; omega
      · rcases adj_v_out Φ hi hjk (hadj _) with hu | hnext | ⟨hcl, _⟩
        · have h2 := congrArg Fin.val (σ.injective (hu.trans hsep.symm))
          dsimp [rowV_PL55] at h2; omega
        · exact hnext
        · have h2 := congrArg Fin.val (σ.injective (hcl.trans hc.symm))
          dsimp [rowV_PL55] at h2; omega
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [h3, h4]; exact hv_eq
    · by_cases hjk' : j < k
      · exact hlt j hjk'
      · obtain rfl : j = k := by omega
        exact hv_eq

lemma bwd_sweep (Φ : ThreeSATInstance) (σ : Equiv.Perm (Fin (dhcN_PL55 Φ)))
    (hadj : ∀ x, (dhcDigraph_PL55 Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i : ℕ} (hi : i < Φ.numVars)
    (hstart : σ (hubV_PL55 Φ i) = rowV_PL55 Φ i (3 * Φ.clauses.length + 2) hi) :
    ∀ (d : ℕ) (hd : d ≤ Φ.clauses.length),
      σ (rowV_PL55 Φ i (3 * (Φ.clauses.length - d) + 2) hi (by omega)) =
        rowV_PL55 Φ i (3 * (Φ.clauses.length - d) + 1) hi (by omega) ∧
      ∀ j, Φ.clauses.length - d ≤ j → ∀ (hj2 : j < Φ.clauses.length),
        σ (rowV_PL55 Φ i (3 * j + 2) hi (by omega)) = rowV_PL55 Φ i (3 * j + 1) hi (by omega) := by
  intro d; induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    refine ⟨?_, fun _ hj1 hj2 ↦ by omega⟩
    have h_out : σ (rowV_PL55 Φ i (3 * Φ.clauses.length + 1) hi) ≠
        rowV_PL55 Φ i (3 * Φ.clauses.length + 2) hi := fun he ↦ by
      have := congrArg Fin.val (σ.injective (he.trans hstart.symm))
      dsimp [hubV_PL55, rowV_PL55] at this; omega
    by_contra hne
    refine sep_forced_right hadj hno2 hi le_rfl (fun he ↦ hne ?_) (fun he ↦ h_out he)
    rw [← he, σ.apply_symm_apply]
  | succ d ih =>
    intro hd
    rcases ih (by omega) with ⟨hnext, hge⟩
    let k := Φ.clauses.length - (d + 1)
    have hjk : k < Φ.clauses.length := by omega
    have h5d : rowV_PL55 Φ i (3 * (Φ.clauses.length - d) + 2) hi (by omega) =
        rowV_PL55 Φ i (3 * k + 5) hi (by omega) := Fin.ext (by dsimp [rowV_PL55, k]; omega)
    have h4d : rowV_PL55 Φ i (3 * (Φ.clauses.length - d) + 1) hi (by omega) =
        rowV_PL55 Φ i (3 * k + 4) hi (by omega) := Fin.ext (by dsimp [rowV_PL55, k]; omega)
    have hnext_eq : σ (rowV_PL55 Φ i (3 * k + 5) hi (by omega)) =
        rowV_PL55 Φ i (3 * k + 4) hi (by omega) := by
      rw [← h5d, ← h4d]; exact hnext
    have h4k : rowV_PL55 Φ i (3 * (k + 1) + 1) hi (by omega) = rowV_PL55 Φ i (3 * k + 4) hi (by omega) :=
      Fin.ext (by dsimp [rowV_PL55]; omega)
    have h3k : rowV_PL55 Φ i (3 * (k + 1)) hi (by omega) = rowV_PL55 Φ i (3 * k + 3) hi (by omega) :=
      Fin.ext (by dsimp [rowV_PL55]; omega)
    have h5k : rowV_PL55 Φ i (3 * (k + 1) + 2) hi (by omega) = rowV_PL55 Φ i (3 * k + 5) hi (by omega) :=
      Fin.ext (by dsimp [rowV_PL55]; omega)
    have hsep : σ (rowV_PL55 Φ i (3 * k + 4) hi (by omega)) =
        rowV_PL55 Φ i (3 * k + 3) hi (by omega) := by
      have had := adj_sep_out Φ hi (by omega : k + 1 ≤ Φ.clauses.length)
        (hadj (rowV_PL55 Φ i (3 * (k + 1) + 1) hi (by omega)))
      rw [h4k, h3k, h5k] at had
      exact had.resolve_right fun h5 ↦ hno2 _ (by rw [hnext_eq, h5])
    have hu_eq : σ (rowV_PL55 Φ i (3 * k + 2) hi) = rowV_PL55 Φ i (3 * k + 1) hi := by
      rcases adj_v_out Φ hi hjk (hadj _) with hu | hs | ⟨hc, _⟩
      · rcases adj_u_out Φ hi hjk (hadj _) with hprev | hv | ⟨hcl, _⟩
        · exact hprev
        · exact (hno2 _ (by rw [hu, hv])).elim
        · exfalso
          refine sep_forced_right hadj hno2 hi (by omega : k ≤ Φ.clauses.length)
            (fun he ↦ ?_) (fun he ↦ ?_)
          · have h1 : clV_PL55 Φ k hjk = rowV_PL55 Φ i (3 * k + 1) hi := by
              rw [← hcl, ← he, σ.apply_symm_apply]
            have hlt :=
              (rowV_off_div_mod_PL55 Φ hi (by omega : 3 * k + 1 < 3 * Φ.clauses.length + 3)).2.2.2
            have h2 := congrArg Fin.val h1; dsimp [clV_PL55] at h2; omega
          · have h2 := congrArg Fin.val (σ.injective (he.trans hu.symm))
            dsimp [rowV_PL55] at h2; omega
      · exact (hno2 _ (by rw [hsep, hs])).elim
      · rcases adj_u_out Φ hi hjk (hadj _) with hprev | hv | ⟨hcl, _⟩
        · exact hprev
        · have h2 := congrArg Fin.val (σ.injective (hv.trans hsep.symm))
          dsimp [rowV_PL55] at h2; omega
        · have h2 := congrArg Fin.val (σ.injective (hcl.trans hc.symm))
          dsimp [rowV_PL55] at h2; omega
    refine ⟨hu_eq, fun j hj1 hj2 ↦ ?_⟩
    by_cases hjk' : k + 1 ≤ j
    · exact hge j (by omega) hj2
    · obtain rfl : j = k := by omega
      exact hu_eq

lemma threeSATToDirectedHamiltonian_sound (Φ : ThreeSATInstance)
    (h : threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianLanguage) :
    Φ ∈ threeSATLanguage := by
  rw [mem_directedHamiltonianLanguage_iff] at h
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  by_cases h0 : Φ.numVars = 0
  · by_cases hem : Φ.clauses.isEmpty
    · refine ⟨fun _ ↦ false, fun c hc ↦ ?_⟩
      have hnil : Φ.clauses = [] := List.isEmpty_iff.mp hem
      rw [hnil] at hc; cases hc
    · have hfalse : threeSATToDirectedHamiltonian Φ = emptyThreeFinDigraph := by
        simp [threeSATToDirectedHamiltonian_def, h0, hem]
      rw [hfalse] at h
      exact (emptyThreeFinDigraph_not_mem (mem_directedHamiltonianLanguage_iff.mpr h)).elim
  · have hn : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero h0
    rw [threeSATToDirectedHamiltonian_eq_core_PL55 hn] at h
    have hN5 : 5 ≤ dhcN_PL55 Φ := five_le_dhcN_PL55 hn
    have hham : (dhcDigraph_PL55 Φ).IsHamiltonian := h.2
    rw [Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)] at hham
    rcases hham with ⟨e0, he0⟩
    let e : Fin (dhcN_PL55 Φ) ≃ Fin (dhcN_PL55 Φ) := (finCongr (Fintype.card_fin (dhcN_PL55 Φ)).symm).trans e0
    have : NeZero (dhcN_PL55 Φ) := ⟨by omega⟩
    let σ : Equiv.Perm (Fin (dhcN_PL55 Φ)) :=
      (e.symm.trans (Equiv.addRight (1 : Fin (dhcN_PL55 Φ)))).trans e
    have hσ_adj : ∀ x : Fin (dhcN_PL55 Φ), (dhcDigraph_PL55 Φ).Adj x (σ x) := by
      intro x
      have heq : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hsucc : σ x = e ⟨((e.symm x).1 + 1) % dhcN_PL55 Φ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [σ, Equiv.trans_apply, Equiv.coe_addRight]; congr 1; ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < dhcN_PL55 Φ)]
      rw [hsucc]; nth_rw 1 [heq]
      have hstep := he0 (finCongr (Fintype.card_fin (dhcN_PL55 Φ)).symm (e.symm x))
      have hmod :
          (((finCongr (Fintype.card_fin (dhcN_PL55 Φ)).symm (e.symm x)).1 + 1) %
            Fintype.card (Fin (dhcN_PL55 Φ))) =
          ((e.symm x).1 + 1) % dhcN_PL55 Φ := by
        simp [Fintype.card_fin]
      simpa [e, hmod] using hstep
    have hσ_no2 : ∀ x : Fin (dhcN_PL55 Φ), σ (σ x) ≠ x := fun x h2 ↦ by
      have h1 : e (e.symm x + 1 + 1) = e (e.symm x) := by
        simpa [σ, Equiv.trans_apply, Equiv.coe_addRight, Equiv.symm_apply_apply] using h2
      have hadd := e.injective h1
      have h2z : (1 + 1 : Fin (dhcN_PL55 Φ)) = 0 := by
        calc (1 + 1 : Fin (dhcN_PL55 Φ)) = (e.symm x + 1 + 1) - e.symm x := by
              symm; rw [add_assoc, add_sub_cancel_left]
          _ = e.symm x - e.symm x := by rw [hadd]
          _ = 0 := sub_self _
      have h3 : (1 + 1 : Fin (dhcN_PL55 Φ)).1 = 0 := congrArg Fin.val h2z
      have h2m : (1 + 1 : Fin (dhcN_PL55 Φ)).1 = 2 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < dhcN_PL55 Φ)]
      omega
    let τ : Fin Φ.numVars → Bool := fun i ↦ decide (σ (hubV_PL55 Φ i.1) = rowV_PL55 Φ i.1 0 i.2)
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hcl_in := hσ_adj (σ.symm (clV_PL55 Φ j hj))
    rw [σ.apply_symm_apply] at hcl_in
    rcases adj_to_clV Φ hj hcl_in with ⟨i, ⟨hx, hlit⟩ | ⟨hx, hlit⟩⟩
    · have hσx : σ (rowV_PL55 Φ i.1 (3 * j + 2) i.2) = clV_PL55 Φ j hj := by
        rw [← hx, σ.apply_symm_apply]
      have hτi : τ i = true := by
        by_contra htf
        have hfalse : τ i = false := Bool.eq_false_iff.mpr htf
        have hne_L : σ (hubV_PL55 Φ i.1) ≠ rowV_PL55 Φ i.1 0 i.2 := by simpa [τ] using hfalse
        have hR : σ (hubV_PL55 Φ i.1) = rowV_PL55 Φ i.1 (3 * Φ.clauses.length + 2) i.2 :=
          (adj_from_hubV Φ i.2 (hσ_adj _)).resolve_left hne_L
        have hu_sep := (bwd_sweep Φ σ hσ_adj hσ_no2 i.2 hR Φ.clauses.length le_rfl).2 j
          (by omega) hj
        have hlt :=
          (rowV_off_div_mod_PL55 Φ i.2 (by omega : 3 * j + 1 < 3 * Φ.clauses.length + 3)).2.2.2
        have hbad := congrArg Fin.val (hu_sep.symm.trans hσx)
        dsimp [clV_PL55] at hbad; omega
      have hlit' : clauseHasLit_PL55 Φ j i.1 (τ i) = true := by simpa [hτi] using hlit
      exact satisfies_of_clauseHasLit Φ hj hlit'
    · have hσx : σ (rowV_PL55 Φ i.1 (3 * j + 3) i.2) = clV_PL55 Φ j hj := by
        rw [← hx, σ.apply_symm_apply]
      have hτi : τ i = false := by
        cases hti : τ i
        · rfl
        · exfalso
          have hL : σ (hubV_PL55 Φ i.1) = rowV_PL55 Φ i.1 0 i.2 := by simpa [τ] using hti
          have hv_sep := (fwd_sweep Φ σ hσ_adj hσ_no2 i.2 hL Φ.clauses.length le_rfl).2 j hj
          have hlt :=
            (rowV_off_div_mod_PL55 Φ i.2 (by omega : 3 * j + 4 < 3 * Φ.clauses.length + 3)).2.2.2
          have hbad := congrArg Fin.val (hv_sep.symm.trans hσx)
          dsimp [clV_PL55] at hbad; omega
      have hlit' : clauseHasLit_PL55 Φ j i.1 (τ i) = true := by simpa [hτi] using hlit
      exact satisfies_of_clauseHasLit Φ hj hlit'

/-- Exact Karp soundness and completeness into `directedHamiltonianMinThreeLanguage`:
`threeSATToDirectedHamiltonian Φ` is a directed Hamiltonian graph on at least three vertices if
and only if `Φ` is satisfiable. -/
theorem threeSATToDirectedHamiltonian_mem_minThree_iff (Φ : ThreeSATInstance) :
    threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianMinThreeLanguage ↔
      Φ ∈ threeSATLanguage := by
  refine ⟨fun h ↦ threeSATToDirectedHamiltonian_sound Φ ?_,
    threeSATToDirectedHamiltonian_mem_minThree_of_mem Φ⟩
  rw [mem_directedHamiltonianMinThreeLanguage_iff] at h
  exact mem_directedHamiltonianLanguage_iff.mpr ⟨by omega, h.2⟩

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst_PL55 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL55 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL55 [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma pmul_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma psub_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma pdiv_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

lemma pmod_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

lemma ple_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

lemma plt_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

lemma peq_PL55 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

end LocalCombinators

lemma encodeFinDigraph_getElem_PL55 (I : Digraph.FinDigraph) (i j : Fin I.1) :
    (Digraph.encodeFinDigraph I)[i.1 * I.1 + j.1]'(by
        rw [Digraph.length_encodeFinDigraph]; nlinarith [i.2, j.2]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.2]) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange I.1) i.1 (by simp)
  have hdef := Digraph.encodeFinDigraph_def I
  simp only [hdef]; rw [hres]; simp [f]

lemma computableInPolyTime_clauseHasLit (pol : Bool) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ clauseHasLit_PL55 q.1 q.2.1 q.2.2 pol) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ :
      ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) := pfst_PL55
  have hj : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd_PL55.comp pfst_PL55
  have hi : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd_PL55.comp psnd_PL55
  have hΦj := hΦ.prodMk hj
  have h1 := (peq_PL55 (hΦj.comp computableInPolyTime_clauseLit1Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit1Pol).beq_bool (pconst_PL55 pol))
  have h2 := (peq_PL55 (hΦj.comp computableInPolyTime_clauseLit2Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit2Pol).beq_bool (pconst_PL55 pol))
  have h3 := (peq_PL55 (hΦj.comp computableInPolyTime_clauseLit3Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit3Pol).beq_bool (pconst_PL55 pol))
  exact ((h1.or h2).or h3).of_eq fun ⟨_, _, _⟩ ↦ rfl

lemma computableInPolyTime_dhcFwdStep :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ dhcFwdStep_PL55 q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ :
      ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) := pfst_PL55
  have ha : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd_PL55.comp pfst_PL55
  have hb : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd_PL55.comp psnd_PL55
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hW := padd_PL55 (pmul_PL55 (pconst_PL55 3) hm) (pconst_PL55 3)
  have hrowBase := padd_PL55 hn (pconst_PL55 1)
  have hclBase := padd_PL55 hrowBase (pmul_PL55 hn hW)
  exact ((((ple_PL55 hrowBase ha).and (plt_PL55 ha hclBase)).and
    (plt_PL55 (padd_PL55 (pmod_PL55 (psub_PL55 ha hrowBase) hW) (pconst_PL55 1)) hW)).and
    (peq_PL55 hb (padd_PL55 ha (pconst_PL55 1)))).of_eq fun ⟨Φ, a, b⟩ ↦ by
      simp only [dhcFwdStep_PL55, Function.comp_apply]

lemma computableInPolyTime_dhcEdge :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ dhcEdge_PL55 q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ :
      ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) := pfst_PL55
  have hx : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd_PL55.comp pfst_PL55
  have hy : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd_PL55.comp psnd_PL55
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hW := padd_PL55 (pmul_PL55 (pconst_PL55 3) hm) (pconst_PL55 3)
  have hrowBase := padd_PL55 hn (pconst_PL55 1); have hclBase := padd_PL55 hrowBase (pmul_PL55 hn hW)
  have hoffX := psub_PL55 hx hrowBase; have hoffY := psub_PL55 hy hrowBase
  have hjY := psub_PL55 hy hclBase; have hjX := psub_PL55 hx hclBase
  have hhubClose := (peq_PL55 hx hn).and (peq_PL55 hy (pconst_PL55 0))
  have h3m2 := padd_PL55 (pmul_PL55 (pconst_PL55 3) hm) (pconst_PL55 2)
  have hhubToRow := (plt_PL55 hx hn).and
    ((peq_PL55 hy (padd_PL55 hrowBase (pmul_PL55 hx hW))).or (peq_PL55 hy (padd_PL55 (padd_PL55 hrowBase (pmul_PL55 hx hW)) h3m2)))
  have hrowToHub := ((ple_PL55 (pconst_PL55 1) hy).and (ple_PL55 hy hn)).and
    ((peq_PL55 hx (padd_PL55 hrowBase (pmul_PL55 (psub_PL55 hy (pconst_PL55 1)) hW))).or
      (peq_PL55 hx (padd_PL55 (padd_PL55 hrowBase (pmul_PL55 (psub_PL55 hy (pconst_PL55 1)) hW)) h3m2)))
  have hrowStep := computableInPolyTime_dhcFwdStep.or
    ((hΦ.prodMk (hy.prodMk hx)).comp computableInPolyTime_dhcFwdStep)
  have hlitPosY := (hΦ.prodMk (hjY.prodMk (pdiv_PL55 hoffX hW))).comp
    (computableInPolyTime_clauseHasLit true)
  have hlitNegY := (hΦ.prodMk (hjY.prodMk (pdiv_PL55 hoffX hW))).comp
    (computableInPolyTime_clauseHasLit false)
  have hrowToCl := ((((ple_PL55 hclBase hy).and (plt_PL55 hy (padd_PL55 hclBase hm))).and
      (ple_PL55 hrowBase hx)).and (plt_PL55 hx hclBase)).and
    (((peq_PL55 (pmod_PL55 hoffX hW) (padd_PL55 (pmul_PL55 (pconst_PL55 3) hjY) (pconst_PL55 2))).and hlitPosY).or
      ((peq_PL55 (pmod_PL55 hoffX hW) (padd_PL55 (pmul_PL55 (pconst_PL55 3) hjY) (pconst_PL55 3))).and hlitNegY))
  have hlitPosX := (hΦ.prodMk (hjX.prodMk (pdiv_PL55 hoffY hW))).comp
    (computableInPolyTime_clauseHasLit true)
  have hlitNegX := (hΦ.prodMk (hjX.prodMk (pdiv_PL55 hoffY hW))).comp
    (computableInPolyTime_clauseHasLit false)
  have hclToRow := ((((ple_PL55 hclBase hx).and (plt_PL55 hx (padd_PL55 hclBase hm))).and
      (ple_PL55 hrowBase hy)).and (plt_PL55 hy hclBase)).and
    (((peq_PL55 (pmod_PL55 hoffY hW) (padd_PL55 (pmul_PL55 (pconst_PL55 3) hjX) (pconst_PL55 3))).and hlitPosX).or
      ((peq_PL55 (pmod_PL55 hoffY hW) (padd_PL55 (pmul_PL55 (pconst_PL55 3) hjX) (pconst_PL55 2))).and hlitNegX))
  exact (((((hhubClose.or hhubToRow).or hrowToHub).or hrowStep).or hrowToCl).or hclToRow).of_eq
    fun ⟨Φ, x, y⟩ ↦ by simp only [dhcEdge_PL55, Function.comp_apply]

lemma computableInPolyTime_threeSATToDirectedHamiltonianCore :
    ComputableInPolyTime encodeThreeSAT Digraph.encodeFinDigraph
      threeSATToDirectedHamiltonianCore_PL55 := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst_PL55
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd_PL55
  have hm := computableInPolyTime_numClauses_threeSAT
  have hn := computableInPolyTime_numVars_threeSAT
  have hN0 : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (threeSATToDirectedHamiltonianCore_PL55 Φ).1) :=
    padd_PL55 (padd_PL55 (padd_PL55 hn (pconst_PL55 1)) (pmul_PL55 hn (padd_PL55 (pmul_PL55 (pconst_PL55 3) hm) (pconst_PL55 3)))) hm
  have hN := hΦ.comp hN0
  have hentry :=
    (hΦ.prodMk ((pdiv_PL55 hk hN).prodMk (pmod_PL55 hk hN))).comp computableInPolyTime_dhcEdge
  refine ((pmul_PL55 hN0 hN0).build_bool_list hentry).of_encode_eq fun Φ ↦ ?_
  let I := threeSATToDirectedHamiltonianCore_PL55 Φ
  have hI1 : I.1 = dhcN_PL55 Φ := rfl
  have hpos : 0 < I.1 := by rw [hI1, dhcN_def_PL55]; omega
  refine List.ext_getElem
      (by simp only [Digraph.length_encodeFinDigraph, List.length_map, List.length_range])
      fun k hk1 _ ↦ ?_
  rw [Digraph.length_encodeFinDigraph] at hk1
  let u : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
  have hmul : u.1 * I.1 + v.1 = k := by
    dsimp [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hget := encodeFinDigraph_getElem_PL55 I u v
  simp only [hmul] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Function.comp_apply]
  change (dhcEdge_PL55 Φ (k / I.1) (k % I.1) = true) ↔ (dhcEdge_PL55 Φ (k / I.1) (k % I.1) = true)
  rfl

/-- The Karp reduction `threeSATToDirectedHamiltonian` is computable in polynomial time from
`encodeThreeSAT` to `Digraph.encodeFinDigraph`. -/
theorem computableInPolyTime_threeSATToDirectedHamiltonian :
    ComputableInPolyTime encodeThreeSAT Digraph.encodeFinDigraph
      threeSATToDirectedHamiltonian := by
  have h0 := peq_PL55 computableInPolyTime_numVars_threeSAT (pconst_PL55 0)
  have hm0 := peq_PL55 computableInPolyTime_numClauses_threeSAT (pconst_PL55 0)
  have hbase := ComputableInPolyTime.ite hm0
    (pconst_PL55 (eb := Digraph.encodeFinDigraph) directedTriangleFinDigraph)
    (pconst_PL55 (eb := Digraph.encodeFinDigraph) emptyThreeFinDigraph)
  refine (ComputableInPolyTime.ite h0 hbase
    computableInPolyTime_threeSATToDirectedHamiltonianCore).of_eq fun Φ ↦ ?_
  by_cases hn0 : Φ.numVars = 0
  · by_cases hm : Φ.clauses.length = 0
    · have hem : Φ.clauses.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hm
      simp [threeSATToDirectedHamiltonian_def, hn0, hm, hem]
    · have hem : Φ.clauses.isEmpty = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hm (List.isEmpty_iff_length_eq_zero.mp h))
      simp [threeSATToDirectedHamiltonian_def, hn0, hm, hem]
  · have hn1 : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero hn0
    rw [threeSATToDirectedHamiltonian_eq_core_PL55 hn1]
    simp [hn0]

/-- Polynomial-time many-one reduction from canonical 3-SAT to
`directedHamiltonianMinThreeLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree :
    PolyTimeManyOneReducible encodeThreeSAT Digraph.encodeFinDigraph
      threeSATLanguage directedHamiltonianMinThreeLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToDirectedHamiltonian, computableInPolyTime_threeSATToDirectedHamiltonian,
      fun Φ ↦ (threeSATToDirectedHamiltonian_mem_minThree_iff Φ).symm⟩

end Computability

end

end PLM55
