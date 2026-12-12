# Worked examples

Five short sections, from running the shipped examples to writing a polynomial-time decider of your own.
Everything here was run on the pinned toolchain (Lean v4.33.1, Mathlib v4.33.1) from a fresh clone; the outputs
shown are the ones it printed. Build first (see the [usage guide](usage.md)):

```bash
lake exe cache get                 # pinned dependencies and prebuilt Mathlib
lake build Examples                # section 1: the shipped examples
lake build TM2Core Gadgets         # sections 2 to 5: every module the scratch files import
```

`lake build Examples` alone is not enough for section 5, which imports `TM2Core.DirectedHamiltonian`.

## Contents

- [1. The shipped examples](#1-the-shipped-examples)
- [2. Running the verifier on graphs of your own](#2-running-the-verifier-on-graphs-of-your-own)
- [3. Watching a reduction work](#3-watching-a-reduction-work)
- [4. Writing a polynomial-time decider](#4-writing-a-polynomial-time-decider)
- [5. The headline theorems and their axioms](#5-the-headline-theorems-and-their-axioms)

## 1. The shipped examples

[examples/Examples.lean](../examples/Examples.lean) is compiled by every `lake build` (and by CI). Its three
`#eval` lines print, in the build log:

```
info: examples/Examples.lean:97:0: 4
info: examples/Examples.lean:123:0: true
info: examples/Examples.lean:126:0: false
```

The file has six parts.

1. **A language in P, built from combinators.** `evenLength_cpt` proves that `x ↦ decide (x.length % 2 = 0)`
   is computable in polynomial time by composing four one-line machines from `Gadgets.Helpers`: `qlen` (the
   length, in unary), `qmod`, `qconst` and `qeq`. `evenLength_polyTime` then applies `TM2Glue.polyTime_of_cpt`
   to get the same decider with every stack alphabet finite, the notion of polynomial time that the statements
   use.
2. **The statements' conventions are the toolkit's.** `OMA.S_mo_314508.InNP L ↔ TM2Glue.InNP L` and the same for
   `NPHard` hold by `Iff.rfl`: the definitions are the same terms, so the toolkit's theorems apply to the
   statement without any conversion.
3. **Cook-Levin.** Any `TM2Glue.InNP L` reduces to 3-SAT in polynomial time
   (`polyTimeManyOneReducible_of_inNP_threeSAT` after `TM2Glue.inNP_paper_of_inNP`), and a reduction from 3-SAT
   is all `TM2Glue.NPHard` needs (`TM2Glue.npHard_of_threeSAT`).
4. **Finite alphabets.** `TM2Fin.finitize` turns any polynomial-time machine with output alphabet `Bool` into one
   whose stack alphabets are all finite.
5. **A chain of reductions.** For a 3-CNF formula `F`, `F.Sat ↔ Gadgets.DecV (Gadgets.wireV (Gadgets.toM F))`:
   `F` is satisfiable iff its monotone not-all-equal image `toM F` is (`toM_iff`), iff the port table of
   Bang-Jensen and Yeo's digraph for `toM F` splits into two arc-disjoint Hamiltonian cycles (`dec_iff`). For
   the one-clause formula `x₀ ∨ x₀ ∨ x₀` (`tiny`), `toM tiny` has five variables (checked by `rfl`) and four
   clauses (the first `#eval`).
6. **The cycle permutation graph verifier on the Petersen graph.** The outer 5-cycle `0 1 2 3 4` and the inner
   pentagram `5 7 9 6 8` are the two induced cycles. The verifier `Gadgets.vfy` reads
   `encodePair (x, w)`, where `x` is the 10 × 10 adjacency matrix and the witness `w` a 10 × 10 permutation
   matrix listing the vertices of the two cycles in order. It accepts that witness (`true`) and rejects the
   identity (`false`), because `5 6 7 8 9` is not a cycle of the graph.

## 2. Running the verifier on graphs of your own

Save this as `Verifier.lean` in the repository folder:

```lean
import Gadgets.CyclePermutationVerifier
import TM2Core.Glue

open Gadgets

/-- The row-major adjacency matrix of a graph on `0 … n-1`. -/
def adjMatrix (n : ℕ) (adj : ℕ → ℕ → Bool) : List Bool :=
  (List.range (n * n)).map fun k => adj (k / n) (k % n)

/-- The witness for an ordering `p` of the vertices: row `r` names the vertex `p[r]`. -/
def permMatrix (p : List ℕ) : List Bool :=
  (List.range (p.length * p.length)).map fun k => p.getD (k / p.length) 0 == k % p.length

/-- The prism: the triangles `0 1 2` and `3 4 5`, joined by the edges `i — i + 3`. -/
def prism : List Bool := adjMatrix 6 fun i j =>
  (i < 3 && j < 3 && i != j) || (3 ≤ i && 3 ≤ j && i != j) || i + 3 == j || j + 3 == i

/-- `K₃,₃`: each of `0 1 2` joined to each of `3 4 5`. -/
def k33 : List Bool := adjMatrix 6 fun i j => (i < 3 && 3 ≤ j) || (3 ≤ i && j < 3)

-- true: positions 0 1 2 and 3 4 5 hold the two triangles
#eval vfy (TM2Glue.encodePair (prism, permMatrix [0, 1, 2, 3, 4, 5]))

-- false for all 720 orderings: K₃,₃ has no triangle
#eval (List.range 6).permutations.any fun p => vfy (TM2Glue.encodePair (k33, permMatrix p))
```

and run it:

```bash
lake env lean Verifier.lean
```

```
true
false
```

The prism (two triangles joined by a perfect matching) is the smallest cycle permutation graph the statement
allows (`m = 3`); `K₃,₃` is cubic and connected but has no triangle, so no ordering of its six vertices passes.
Because the verifier is sound and complete (`P156.vfy_sound`, `P156.vfy_complete`, proved for the development
copy of the same function), trying every witness decides the question, but slowly: the verifier works on unary
counts, and the second line takes about a minute and a half. That is fine for a polynomial-time proof and a
reminder that `#eval` of these machines is meant for small inputs.

## 3. Watching a reduction work

Save this as `Reduction.lean`:

```lean
import Gadgets.MonotoneNAE

open Gadgets

/-- `(x₀ ∨ ¬x₁ ∨ x₂) ∧ (¬x₀ ∨ x₁ ∨ x₁)`: three variables, two clauses. -/
def F : S3 := ⟨3, [((0, true), (1, false), (2, true)), ((0, false), (1, true), (1, true))]⟩

#eval (toM F).numVars          -- 2·3 + 2·2 + 1 = 11
#eval (toM F).clauses.length   -- 3 + 3·2 = 9
#eval (toM F).clauses.map fun c => (c.1.val, c.2.1.val, c.2.2.val)

-- `toM_iff F` says that `toM F` is not-all-equal satisfiable iff `F` is satisfiable.
#check toM_iff F
```

```bash
lake env lean Reduction.lean
```

```
11
9
[(0, 3, 3), (1, 4, 4), (2, 5, 5), (0, 4, 6), (8, 2, 10), (6, 8, 8), (3, 1, 7), (9, 1, 10), (7, 9, 9)]
toM_iff F : (toM F).Feasible ↔ F.Sat
```

Reading the output against the construction in [Gadgets.MonotoneNAE](../Gadgets/MonotoneNAE.lean): variables `0 1 2`
are `P x`, `3 4 5` are `N x`, `6 7` are `Y j`, `8 9` are `Y' j`, and `10` is `Z`. The first three clauses
`(P x, N x, N x)` force `N x = ¬P x`; for the clause `x₀ ∨ ¬x₁ ∨ x₂` come `(P 0, N 1, Y 0)`, `(Y' 0, P 2, Z)` and
`(Y 0, Y' 0, Y' 0)`, and likewise for the second clause.

## 4. Writing a polynomial-time decider

The machines are never written by hand: you prove that a Lean function is computable in polynomial time by
composing the combinators. Save this as `Majority.lean`:

```lean
import Gadgets.Helpers
import TM2Core.Glue

open Computability Gadgets

/-- The number of ones in `x`, in unary, is computable in polynomial time. -/
theorem ones_cpt : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
    (fun x => ((List.range x.length).filter fun i => x.getD i false).length) :=
  (qlen (computableInPolyTime_id _)).count_lt (qgetD qfst qsnd)

/-- Bit strings with more ones than zeros form a language in P. -/
theorem majority_inP : InP (id : List Bool → List Bool)
    {x | x.length < 2 * ((List.range x.length).filter fun i => x.getD i false).length} :=
  ⟨_, fun _ => by simp, qlt (qlen (computableInPolyTime_id _)) (qmul (qconst 2) ones_cpt)⟩

/-- The same decider, with every stack alphabet finite: the statements' `PolyTime`. -/
theorem majority_polyTime : TM2Glue.PolyTime (id : List Bool → List Bool) encodeBool
    (fun x => decide (x.length < 2 * ((List.range x.length).filter fun i => x.getD i false).length)) :=
  TM2Glue.polyTime_of_cpt (qlt (qlen (computableInPolyTime_id _)) (qmul (qconst 2) ones_cpt))

#print axioms majority_inP
```

```bash
lake env lean Majority.lean
```

```
'majority_inP' depends on axioms: [propext, Classical.choice, Quot.sound]
```

How it fits together:

- `computableInPolyTime_id _` is the identity machine on bit strings, and `qlen` turns it into "the length, in
  unary";
- `count_lt` counts the `i < bound x` for which a polynomial-time predicate of `(x, i)` holds; here the
  predicate is "bit `i` of `x`", `qgetD qfst qsnd`, which reads the pair `(x, i)` with the projections;
- `qmul (qconst 2) ones_cpt` doubles the count and `qlt` compares, giving a Boolean decider; `InP` asks for a
  decider and the proof that it decides the set (`by simp`);
- `TM2Glue.polyTime_of_cpt` restricts the stack alphabets to finite ones.

The development sources build their verifiers the same way, only larger: compare `MO314508.vfy` and
`MO314508.cvfy` in [Solutions/MO314508/M5.lean](../Solutions/MO314508/M5.lean) and
[M6.lean](../Solutions/MO314508/M6.lean).

## 5. The headline theorems and their axioms

```lean
import TM2Core.Glue
import TM2Core.DirectedHamiltonian
import Gadgets.MonotoneNAE
import Gadgets.BangJensenYeo.Equivalence

#check @TM2Fin.finitize
#check @Computability.polyTimeManyOneReducible_of_inNP_threeSAT
#check @Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree
#print axioms Gadgets.dec_iff
```

Saved as `Headlines.lean` and run with `lake env lean Headlines.lean`, this prints the statements of finite
alphabets, Cook-Levin and 3-SAT to directed Hamiltonian cycle, then
`'Gadgets.dec_iff' depends on axioms: [propext, Classical.choice, Quot.sound]`. To check all 23 headline targets
at once, run `python3 scripts/check_axioms.py` after `lake build`.

Delete the scratch files when you are done; they are not part of any library.

---
Text licensed under the [MIT License](../LICENSE), © 2026 Metavert LLC.
