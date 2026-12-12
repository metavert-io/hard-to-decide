/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.MWC
import P156.GlueH

open private OMA.R_mo_156324_R1.WireHamilton OMA.R_mo_156324_R1.encodeWire from OMAReductions.R_mo_156324_R1

/-! Step H2 of reduction mo-156324.R1: the port-table form of Bang-Jensen and Yeo's two arc-disjoint
Hamiltonian cycles problem is NP-hard. -/

namespace P156
open Computability Turing

/-- 3-SAT reduces in polynomial time to the reduction's `WireHamilton` (through monotone
not-all-equal 3-SAT and Bang-Jensen and Yeo's digraph). -/
theorem red_ok : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage
    {x | OMA.R_mo_156324_R1.WireHamilton x} :=
  ⟨redW, credW, fun F => by
    rw [mem_threeSATLanguage_iff, toS3_sat, ← toM_iff, ← wireHamilton_iff, ← redW_eq]
    rfl⟩

/-- **Step H2**: `WireHamilton`, the port-table form of two arc-disjoint Hamiltonian cycles, is NP-hard. -/
theorem h2 : OMA.R_mo_156324_R1.H2 := npHard_of_threeSAT red_ok

end P156
