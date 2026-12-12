/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.H1
import P156.H2
import P156.H3
import P156.H4

/-!
# mo-156324: recognising cycle permutation graphs is NP-complete

The reduction `mo-156324.R1` (written by another Left to Solve contributor; `OMAReductions/R_mo_156324_R1.lean`)
proves the statement's `main` from four steps: `H1` (membership in NP), `H2` (NP-hardness of the port-table
form of two arc-disjoint Hamiltonian cycles), `H3` (the square expansion is computable in polynomial time) and
`H4` (composition). `P156.h1` to `P156.h4` prove the four steps, so the statement follows. On Left to Solve
each step is a file of its own (here proofs/mo_156324_R1_H1.lean to _H4.lean, of which H1 to H3 were filed
there); this module puts the development versions of the four together.
-/

namespace P156

/-- Recognising cycle permutation graphs (connected cubic graphs whose vertices split into two induced cycles
of equal length) is NP-complete, in the conventions of the Left to Solve statement `mo-156324`. -/
theorem main' : type_of% @OMA.S_mo_156324.main :=
  OMA.R_mo_156324_R1.main h1 h2 h3 h4

end P156
