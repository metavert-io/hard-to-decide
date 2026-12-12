/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.VfyD
import G43.Hard

/-!
# mo-43679, assembly: the edge-triple partition problem is NP-complete

Membership in NP (`inNP_yes`, from the verifier of `G43.Vfy`) and hardness for every language in NP
(`hard`, Cook-Levin and then 3-SAT to the edge-triple problem) together prove the statement's `main`.
-/

namespace G43
open OMA.S_mo_43679

/-- **The answer to mo-43679**: the edge-triple partition problem on cubic graphs is in NP and every
language in NP reduces to it in polynomial time (the type of `OMA.S_mo_43679.main`). -/
theorem main' : inNP yesInstances ∧ ∀ L : Set Bits, inNP L → ∃ f : Bits → Bits,
    poly id id f ∧ ∀ x, x ∈ L ↔ f x ∈ yesInstances := ⟨inNP_yes, hard⟩

end G43
