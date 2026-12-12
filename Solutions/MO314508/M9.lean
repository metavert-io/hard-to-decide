/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M8

/-!
# mo-314508, part 9: assembly
-/

namespace MO314508

open Computability Turing

/-- NEARLY-EQUAL-CYCLE-PAIR is in NP in the statement's sense: witnesses of length at most `3|x|`,
checked by `vfy` in polynomial time with finite stack alphabets. -/
theorem inNP_main : OMA.S_mo_314508.InNP OMA.S_mo_314508.NearlyEqualCyclePair := by
  refine ⟨Polynomial.C 3 * Polynomial.X, fun p => vfy (OMA.S_mo_314508.encodePair p), ?_, fun x => ?_⟩
  · have hE : ComputableInPolyTime OMA.S_mo_314508.encodePair (id : List Bool → List Bool)
        OMA.S_mo_314508.encodePair :=
      (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
    exact TM2Glue.polyTime_of_cpt (hE.comp cvfy)
  · constructor
    · intro h
      obtain ⟨w, hw, hv⟩ := vfy_complete h
      exact ⟨w, by simp [hw], hv⟩
    · rintro ⟨w, _, hv⟩
      exact vfy_sound hv

/-- NEARLY-EQUAL-CYCLE-PAIR is NP-hard in the statement's sense: Cook-Levin, PaperLib's reduction from
3-SAT to directed Hamiltonian cycle, then `reduceMap`. -/
theorem npHard_main : OMA.S_mo_314508.NPHard OMA.S_mo_314508.NearlyEqualCyclePair :=
  TM2Glue.npHard_of_threeSAT (polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree.trans
    ⟨reduceMap, cpt_reduceMap, fun I => reduceMap_correct I⟩)

/-- **The answer to mo-314508**: deciding whether a graph has two cycles whose lengths differ by one is
NP-complete (the type of `OMA.S_mo_314508.main`). -/
theorem main' : OMA.S_mo_314508.InNP OMA.S_mo_314508.NearlyEqualCyclePair ∧
    OMA.S_mo_314508.NPHard OMA.S_mo_314508.NearlyEqualCyclePair := ⟨inNP_main, npHard_main⟩

end MO314508
