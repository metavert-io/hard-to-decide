/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.Glue
import TM2Core.CookLevin.Reduction

/-! Statement-side NP-hardness from a 3-SAT reduction (Cook-Levin). Adapted from `TM2Core.Glue`
(`TM2Glue`), re-pointed to the mo-156324 statement. -/

namespace P156
open Computability Turing

/-- `encodePair` is computable in polynomial time from PaperLib's pair encoding. -/
theorem cpt_encodePair :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      OMA.S_mo_156324.encodePair id := by
  have h1 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.fst := computableInPolyTime_fst _ _
  have h2 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := computableInPolyTime_snd _ _
  have hlen : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      unaryUnit (fun p : List Bool × List Bool => p.1.length) :=
    h1.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hrep := PaperLib.Computability.polyTime_list_replicate hlen
    (computableInPolyTime_const _ encodeBool true)
  have hf := PaperLib.Computability.polyTime_list_append
    (PaperLib.Computability.polyTime_list_append
      (PaperLib.Computability.polyTime_list_append hrep
        (computableInPolyTime_const _ (id : List Bool → List Bool) [false])) h1) h2
  exact hf.of_encode_eq fun p => rfl

/-- A language in the statement's `InNP` is in PaperLib's `Computability.InNP`. -/
theorem inNP_paper_of_stmt {P : List Bool → Prop} (h : OMA.S_mo_156324.InNP P) :
    Computability.InNP (id : List Bool → List Bool) {x | P x} := by
  obtain ⟨bound, verify, hV, hiff⟩ := h
  refine ⟨bound, verify, ?_, fun x => hiff x⟩
  have hV' : ComputableInPolyTime OMA.S_mo_156324.encodePair encodeBool verify := cpt_of_polyTime hV
  exact (cpt_encodePair.comp hV').of_eq fun p => rfl

/-- A polynomial-time many-one reduction from PaperLib's 3-SAT to `L` makes `L` NP-hard in the
statement's sense (through Cook-Levin). -/
theorem npHard_of_threeSAT {L : List Bool → Prop}
    (h : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage
      {x | L x}) : OMA.S_mo_156324.NPHard L := by
  intro P hP
  obtain ⟨f, hf, hfL⟩ := (polyTimeManyOneReducible_of_inNP_threeSAT (inNP_paper_of_stmt hP)).trans h
  exact ⟨f, polyTime_of_cpt hf, fun x => hfL x⟩

end P156
