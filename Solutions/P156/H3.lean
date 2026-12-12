/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.E3S

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Loopless OMA.R_mo_156324_R1.encodeWire
  OMA.R_mo_156324_R1.expandedGraph from OMAReductions.R_mo_156324_R1

/-! Step H3 of reduction mo-156324.R1: the square expansion is computable in polynomial time. -/

namespace P156

/-- **Step H3**: some polynomial-time map sends the encoding of each loopless port table on at least
three vertices to the adjacency matrix of its square expansion, and every other string to the empty
string. -/
theorem h3 : OMA.R_mo_156324_R1.H3 := by
  refine ⟨xexp, polyTime_of_cpt cxexp, fun n w hn hw => xexp_enc hn w hw, fun x hx => ?_⟩
  have hv : ¬ xvalid x = true := fun hv => hx (xvalid_sound hv)
  simp [xexp, hv]

end P156
