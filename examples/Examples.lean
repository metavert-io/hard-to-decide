/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): examples.
MIT License © 2026 Metavert LLC.
-/
import TM2Core.Glue
import Gadgets.Helpers
import Gadgets.MonotoneNAE
import Gadgets.BangJensenYeo.Equivalence
import Gadgets.CyclePermutationVerifier
import OMAStatements.S_mo_314508

/-!
# Examples

Short, complete uses of the toolkits. `lake build Examples` compiles this file; the `#eval` lines print
their results in the build log.

1. A language decided in polynomial time, built with the combinators of `Gadgets.Helpers`, then moved to
   finite stack alphabets with `TM2Glue.polyTime_of_cpt`.
2. The statements' NP conventions are the toolkit's: `Iff.rfl`.
3. Cook-Levin: every language in NP (in the statements' sense) reduces to 3-SAT.
4. Finite stack alphabets from any polynomial-time machine with a finite output alphabet.
5. 3-SAT, monotone not-all-equal 3-SAT and Bang-Jensen and Yeo's digraph, chained.
6. The cycle permutation graph verifier, run on the Petersen graph.
-/

open Computability Turing

namespace HardToDecideExamples

/-! ## 1. A polynomial-time decision procedure

The bit strings of even length form a language in P. Each helper (`qlen`, `qmod`, `qeq`, `qconst`) is a
polynomial-time TM2 machine in PaperLib's sense (`ComputableInPolyTime`), and they compose. -/

theorem evenLength_cpt :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun x => decide (x.length % 2 = 0)) :=
  (Gadgets.qeq (Gadgets.qmod (Gadgets.qlen (computableInPolyTime_id (id : List Bool → List Bool)))
    (Gadgets.qconst 2)) (Gadgets.qconst 0)).of_eq fun _ => rfl

/-- The same machine with every stack alphabet finite: the notion of polynomial time that the Left to Solve
complexity statements use. -/
theorem evenLength_polyTime :
    TM2Glue.PolyTime (id : List Bool → List Bool) encodeBool (fun x => decide (x.length % 2 = 0)) :=
  TM2Glue.polyTime_of_cpt evenLength_cpt

/-! ## 2. The statements' conventions are the toolkit's

`TM2Glue` states the definitions of P and NP used by the statements `mo-314508` and `mo-156324`, so the
theorems of `TM2Core.Glue` apply to those statements without conversion. -/

example (L : List Bool → Prop) : OMA.S_mo_314508.InNP L ↔ TM2Glue.InNP L := Iff.rfl

example (L : List Bool → Prop) : OMA.S_mo_314508.NPHard L ↔ TM2Glue.NPHard L := Iff.rfl

/-! ## 3. Cook-Levin

Every language in NP, with a polynomial-time verifier on finite alphabets, reduces to 3-SAT in polynomial
time (PaperLib's theorem, through the bridge of `TM2Core.Glue`). -/

example (L : List Bool → Prop) (h : TM2Glue.InNP L) :
    PolyTimeManyOneReducible (id : List Bool → List Bool) encodeThreeSAT {x | L x} threeSATLanguage :=
  polyTimeManyOneReducible_of_inNP_threeSAT (TM2Glue.inNP_paper_of_inNP h)

/-- A many-one reduction from 3-SAT is all that NP-hardness needs. -/
example (L : List Bool → Prop)
    (h : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage {x | L x}) :
    TM2Glue.NPHard L :=
  TM2Glue.npHard_of_threeSAT h

/-! ## 4. Finite stack alphabets

Machines built with PaperLib's combinators carry intermediate alphabets that need not be finite.
`TM2Fin.finitize` restricts every stack to the symbols the program can push there. -/

example {α : Type} {ea : α → List Bool} {f : α → Bool}
    (M : Turing.TM2ComputableInPolyTime ea encodeBool f) : TM2Glue.PolyTime ea encodeBool f :=
  TM2Fin.finitize M

/-! ## 5. 3-SAT, monotone not-all-equal 3-SAT, and two arc-disjoint Hamiltonian cycles

A 3-CNF formula `F` is satisfiable iff its monotone not-all-equal image `toM F` is, iff the port table of
Bang-Jensen and Yeo's digraph for `toM F` splits into two colour classes that are both connected (`DecV`),
which is the two arc-disjoint Hamiltonian cycles problem in the form the reduction mo-156324.R1 uses. -/

example (F : Gadgets.S3) : F.Sat ↔ Gadgets.DecV (Gadgets.wireV (Gadgets.toM F)) :=
  (Gadgets.toM_iff F).symm.trans (Gadgets.dec_iff _).symm

/-- The formula `x₀ ∨ x₀ ∨ x₀`: one variable and one clause. -/
def tiny : Gadgets.S3 := ⟨1, [((0, true), (0, true), (0, true))]⟩

/-- Its monotone image has `2·1 + 2·1 + 1 = 5` variables. -/
example : (Gadgets.toM tiny).numVars = 5 := rfl

-- Prints `4`: the clauses `(P x, N x, N x)` for the variable and `(Y, Y', Y')`, `(l₁, l₂, Y)`, `(Y', l₃, Z)`
-- for the clause.
#eval (Gadgets.toM tiny).clauses.length

/-! ## 6. The cycle permutation graph verifier on the Petersen graph

The Petersen graph is a cycle permutation graph: the outer 5-cycle `0 1 2 3 4` and the inner 5-cycle
`5 7 9 6 8` (a pentagram), joined by the spokes `i — i + 5`. The verifier `Gadgets.vfy` reads the framed
pair `encodePair (x, w)`: `x` is the 10 × 10 adjacency matrix (row-major) and the witness `w` is a 10 × 10
permutation matrix whose row `r` names the vertex at position `r` (positions `0 … 4` and `5 … 9` are the two
cycles, in cyclic order). -/

/-- Adjacency in the Petersen graph on `0 … 9`. -/
def petersenAdj (i j : ℕ) : Bool :=
  (i < 5 && j < 5 && ((i + 1) % 5 == j || (j + 1) % 5 == i)) ||
  (5 ≤ i && 5 ≤ j && ((i - 5 + 2) % 5 == j - 5 || (j - 5 + 2) % 5 == i - 5)) ||
  (i + 5 == j || j + 5 == i)

/-- The adjacency matrix, row-major. -/
def petersen : List Bool := (List.range 100).map fun k => petersenAdj (k / 10) (k % 10)

/-- The vertex at each position: the outer cycle, then the inner cycle in cyclic order. -/
def position : List ℕ := [0, 1, 2, 3, 4, 5, 7, 9, 6, 8]

/-- The witness: the permutation matrix of `position`. -/
def witness : List Bool := (List.range 100).map fun k => position.getD (k / 10) 0 == k % 10

-- Prints `true`: the verifier accepts the Petersen graph with this witness.
#eval Gadgets.vfy (TM2Glue.encodePair (petersen, witness))

-- Prints `false`: with the identity as witness, `5 6 7 8 9` is not a cycle of the graph.
#eval Gadgets.vfy (TM2Glue.encodePair (petersen, (List.range 100).map fun k => k / 10 == k % 10))

end HardToDecideExamples
