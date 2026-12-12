/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.RedM
import G43.RedC2

/-! # NP-hardness in the statement's sense: Cook–Levin, then 3-SAT ≤ the edge-triple problem -/

namespace G43
open OMA.S_mo_43679 Computability Turing

/-- Re-encoding a pair into the statement's framed form is polynomial-time. -/
theorem cpt_frame : ComputableInPolyTime (encodeProdList (id : Bits → Bits) (id : Bits → Bits))
    (fun p : Bits × Bits => frame p.1 ++ p.2) id := by
  have h1 : ComputableInPolyTime (encodeProdList (id : Bits → Bits) (id : Bits → Bits)) (id : Bits → Bits)
      Prod.fst := qfst
  have h2 : ComputableInPolyTime (encodeProdList (id : Bits → Bits) (id : Bits → Bits)) (id : Bits → Bits)
      Prod.snd := qsnd
  have hf := qapp (qapp (qapp (qrep (qlen h1) true) (qconst [false])) h1) h2
  exact hf.of_encode_eq fun p => rfl

/-- The statement's `inNP` gives PaperLib's `InNP`. -/
theorem inNP_paper {L : Set Bits} (h : inNP L) : Computability.InNP (id : Bits → Bits) L := by
  obtain ⟨verify, c, k, hV, hiff⟩ := h
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ k, verify, ?_, fun x => ?_⟩
  · have hV' : ComputableInPolyTime (fun p : Bits × Bits => frame p.1 ++ p.2) encodeBool verify := hV
    exact (cpt_frame.comp hV').of_eq fun p => rfl
  · rw [hiff x]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]

/-- 3-SAT reduces to the edge-triple problem. -/
theorem red_ok : PolyTimeManyOneReducible encodeThreeSAT (id : Bits → Bits) threeSATLanguage yesInstances :=
  ⟨redB, cred, fun F => by rw [mem_threeSATLanguage_iff, toS3_sat, ← red_eq, sat_mem_yes]⟩

/-- NP-hardness, in the statement's form. -/
theorem hard : ∀ L : Set Bits, inNP L → ∃ f : Bits → Bits,
    poly id id f ∧ ∀ x, x ∈ L ↔ f x ∈ yesInstances := by
  intro L hL
  obtain ⟨f, hf, hfL⟩ := (polyTimeManyOneReducible_of_inNP_threeSAT (inNP_paper hL)).trans red_ok
  exact ⟨f, hf, hfL⟩

end G43
