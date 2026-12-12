/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.BJT

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Loopless
  OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.Decomposes OMA.R_mo_156324_R1.WireHamilton
  OMA.R_mo_156324_R1.contracted OMA.R_mo_156324_R1.coloredArc from OMAReductions.R_mo_156324_R1

/-! # Step H2: the port table of `Φ` is a yes-instance of `WireHamilton` iff `Φ` is NAE-satisfiable -/

namespace P156

theorem decomposes_iff {n : ℕ} (w : RWire n) : OMA.R_mo_156324_R1.Decomposes w ↔ DecV w := Iff.rfl

/-- The reduction's encoding of port tables is injective. -/
theorem encodeWire_inj {n : ℕ} {w w' : RWire n}
    (h : OMA.R_mo_156324_R1.encodeWire w = OMA.R_mo_156324_R1.encodeWire w') : w = w' := by
  ext1 x
  have h1 := encodeWire_getD w ((ptE n).symm x) ((ptE n).symm (w' x))
  have h2 := encodeWire_getD w' ((ptE n).symm x) ((ptE n).symm (w' x))
  rw [h, h2] at h1
  simp only [Equiv.apply_symm_apply] at h1
  exact of_decide_eq_true (h1.symm.trans (by simp))

/-- The numbered port table `wireF Φ` has no loops. -/
theorem loopless_F (Φ : Inst) : OMA.R_mo_156324_R1.Loopless (wireF Φ) := by
  intro p
  change (vnum Φ (wout Φ ((vnum Φ).symm p.1, p.2)).1) ≠ p.1
  intro h
  apply loop_free Φ ((vnum Φ).symm p.1, p.2)
  apply (vnum Φ).injective
  rw [h]
  simp

/-- The encoded port table of `Φ` is a YES instance of the reduction's `WireHamilton` iff `Φ` is
not-all-equal satisfiable. -/
theorem wireHamilton_iff (Φ : Inst) :
    OMA.R_mo_156324_R1.WireHamilton (OMA.R_mo_156324_R1.encodeWire (wireF Φ)) ↔ Φ.Feasible := by
  constructor
  · rintro ⟨n, -, w, -, he, hd⟩
    have hl := congrArg List.length he
    rw [length_encodeWire, length_encodeWire] at hl
    have hn : n = NN Φ := by
      have : 2 * n = 2 * NN Φ := Nat.mul_self_inj.mp hl
      omega
    subst hn
    have hw := encodeWire_inj he
    subst hw
    exact dec_feasible Φ ((decV_conj_iff (vnum Φ) (wireV Φ)).mp hd)
  · intro h
    exact ⟨NN Φ, by unfold NN kk; omega, wireF Φ, loopless_F Φ, rfl,
      (decV_conj_iff (vnum Φ) (wireV Φ)).mpr (feasible_dec Φ h)⟩

end P156
