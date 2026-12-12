/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.TB
import TM2Core.Finitize
import OMAStatements.S_mo_156324

/-! Glue between PaperLib's `ComputableInPolyTime` and the statement's `PolyTime` (finite stack alphabets).
Adapted from `TM2Core.Glue` (`TM2Glue`), re-pointed to the mo-156324 statement. -/

namespace P156
open Computability Turing

/-- PaperLib's polynomial time gives the statement's `PolyTime` (finite stack alphabets). -/
theorem polyTime_of_cpt {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : ComputableInPolyTime ea eb f) : OMA.S_mo_156324.PolyTime ea eb f := by
  obtain ⟨M⟩ := h
  exact TM2Fin.finitize M

/-- The statement's `PolyTime` gives PaperLib's `ComputableInPolyTime`. -/
theorem cpt_of_polyTime {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : OMA.S_mo_156324.PolyTime ea eb f) : ComputableInPolyTime ea eb f :=
  let ⟨M, _⟩ := h; ⟨M⟩

end P156
