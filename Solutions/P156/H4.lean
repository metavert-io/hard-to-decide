/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import OMAReductions.R_mo_156324_R1
import TM2Core.Finitize

/-! Step H4 of reduction mo-156324.R1: polynomial-time maps with finite stack alphabets compose.
PaperLib's `TM2ComputableInPolyTime.comp` builds the composite machine; `TM2Fin.finitize` restricts
its stacks to the symbols it can push (the output alphabet `Bool` is finite). -/

namespace P156

/-- **Step H4**: polynomial-time maps on bit strings with finite stack alphabets compose. -/
theorem h4 : OMA.R_mo_156324_R1.H4 := by
  intro f g hf hg
  obtain ⟨M, -⟩ := hf
  obtain ⟨N, -⟩ := hg
  exact TM2Fin.finitize (M.comp N)

end P156
