/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import TM2Core.CookLevin.Reduction
import TM2Core.Finitize

/-!
# Statement conventions for P and NP, and the bridge to PaperLib

The complexity statements of Left to Solve that this repository answers with finite stack alphabets
(`statements/mo-314508.lean` and `statements/mo-156324.lean`, credited in their files) define NP in the
same way. This file states those conventions under the namespace `TM2Glue`:

* `PolyTime ea eb f`: `f` is computed by a `Turing.TM2ComputableInPolyTime ea eb f` whose stack alphabets
  are all finite;
* `encodePair (x, w)`: `x` with a unary length prefix, then the witness: `1^|x| 0 x w`;
* `InNP L`: a polynomial bound on witness length and a `PolyTime` verifier reading `encodePair (x, w)`;
* `NPHard L`: every `InNP` language reduces to `L` by a `PolyTime` many-one reduction on bit strings.

The definitions are the same terms as the statements' own, so `OMA.S_mo_314508.NPHard L` and
`TM2Glue.NPHard L` are definitionally equal and the theorems below apply to the statements directly
(`examples/Examples.lean` shows this).

The bridge to PaperLib's classes (`Computability.ComputableInPolyTime`, `Computability.InNP`, Karp
reductions):

* `polyTime_of_cpt`, `cpt_of_polyTime`: the two notions of polynomial time agree, through
  `TM2Fin.finitize`;
* `cpt_encodePair`: `encodePair` is computable in polynomial time from PaperLib's pair encoding;
* `inNP_paper_of_inNP`: a language in `InNP` is in PaperLib's `InNP`;
* `npHard_of_threeSAT`: a polynomial-time many-one reduction from 3-SAT gives `NPHard`, through
  PaperLib's Cook-Levin theorem (`polyTimeManyOneReducible_of_inNP_threeSAT`).
-/

namespace TM2Glue

open Turing Computability

/-- Polynomial-time computation by a machine whose stack alphabets are all finite. -/
def PolyTime {α β : Type} (input : α → List Bool) (output : β → List Bool)
    (f : α → β) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime input output f,
    ∀ s, Finite (machine.tm.Γ s)

/-- The input with a unary length prefix, followed by the witness: `1^|x| 0 x w`. -/
def encodePair (p : List Bool × List Bool) : List Bool :=
  List.replicate p.1.length true ++ [false] ++ p.1 ++ p.2

/-- Polynomial-length witnesses checked by a `PolyTime` verifier. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : List Bool × List Bool → Bool),
    PolyTime encodePair (fun b => [b]) verify ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ bound.eval x.length ∧ verify (x, w) = true

/-- Every `InNP` language reduces to `L` by a `PolyTime` many-one reduction. -/
def NPHard (L : List Bool → Prop) : Prop :=
  ∀ P : List Bool → Prop, InNP P →
    ∃ reduce : List Bool → List Bool, PolyTime id id reduce ∧
      ∀ input, P input ↔ L (reduce input)

/-- PaperLib's polynomial time gives `PolyTime` (finite stack alphabets), through `TM2Fin.finitize`:
the output alphabet `Bool` is finite. -/
theorem polyTime_of_cpt {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : ComputableInPolyTime ea eb f) : PolyTime ea eb f := by
  obtain ⟨M⟩ := h
  exact TM2Fin.finitize M

/-- `PolyTime` gives PaperLib's `ComputableInPolyTime` (forget the finite alphabets). -/
theorem cpt_of_polyTime {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : PolyTime ea eb f) : ComputableInPolyTime ea eb f :=
  let ⟨M, _⟩ := h; ⟨M⟩

/-- `encodePair` is computable in polynomial time from PaperLib's pair encoding `encodeProdList id id`. -/
theorem cpt_encodePair :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodePair id := by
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

/-- A language in `InNP` (the statements' sense) is in PaperLib's `Computability.InNP` on bit strings. -/
theorem inNP_paper_of_inNP {P : List Bool → Prop} (h : InNP P) :
    Computability.InNP (id : List Bool → List Bool) {x | P x} := by
  obtain ⟨bound, verify, hV, hiff⟩ := h
  refine ⟨bound, verify, ?_, fun x => hiff x⟩
  have hV' : ComputableInPolyTime encodePair encodeBool verify := cpt_of_polyTime hV
  exact (cpt_encodePair.comp hV').of_eq fun p => rfl

/-- A polynomial-time many-one reduction from PaperLib's 3-SAT to `L` makes `L` NP-hard in the
statements' sense: every `InNP` language reduces to 3-SAT by Cook-Levin
(`polyTimeManyOneReducible_of_inNP_threeSAT`), then to `L`. -/
theorem npHard_of_threeSAT {L : List Bool → Prop}
    (h : PolyTimeManyOneReducible encodeThreeSAT (id : List Bool → List Bool) threeSATLanguage
      {x | L x}) : NPHard L := by
  intro P hP
  obtain ⟨f, hf, hfL⟩ := (polyTimeManyOneReducible_of_inNP_threeSAT (inNP_paper_of_inNP hP)).trans h
  exact ⟨f, polyTime_of_cpt hf, fun x => hfL x⟩

end TM2Glue
