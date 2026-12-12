/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import OMAReductions.R_mo_156324_R1
import P156.V1C

/-! Step H1 of reduction mo-156324.R1: recognising cycle permutation graphs is in NP. -/

namespace P156
open OMA.S_mo_156324 Computability Turing

/-- **Step H1**: recognising cycle permutation graphs is in NP (witness: the two cycles as a
permutation matrix). -/
theorem h1 : OMA.R_mo_156324_R1.H1 := by
  refine ⟨Polynomial.X, fun p => vfy (encodePair p), ?_, fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => vfy_sound hw⟩⟩
  · apply polyTime_of_cpt
    have hE : ComputableInPolyTime encodePair (id : List Bool → List Bool) encodePair :=
      (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
    exact hE.comp cvfy
  · obtain ⟨w, hwl, hw⟩ := vfy_complete hx
    exact ⟨w, by simpa using hwl, hw⟩

end P156
