/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.BJE
import P156.E3K

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Loopless
  OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.Decomposes OMA.R_mo_156324_R1.WireHamilton
  OMA.R_mo_156324_R1.contracted OMA.R_mo_156324_R1.coloredArc from OMAReductions.R_mo_156324_R1

/-! # Step H2: numbering the vertices, and the port table on `Fin N`

`u v ↦ v`, `w v ↦ k + v`, gadget vertex `(j, l, r) ↦ 2k + 18 j + 3 l + r`. Decompositions and loops transfer along
any relabelling of the vertices.
-/

namespace P156

section Conj
variable {V V' : Type} (e : V ≃ V')

/-- Relabel the vertices of a port table. -/
def conjW (w : Equiv.Perm (V × Bool)) : Equiv.Perm (V' × Bool) :=
  ((e.prodCongr (Equiv.refl Bool)).symm.trans w).trans (e.prodCongr (Equiv.refl Bool))

theorem conjW_apply (w : Equiv.Perm (V × Bool)) (x : V' × Bool) :
    conjW e w x = ((e (w (e.symm x.1, x.2)).1), (w (e.symm x.1, x.2)).2) := rfl

theorem conjW_symm_apply (w : Equiv.Perm (V × Bool)) (x : V' × Bool) :
    (conjW e w).symm x = ((e (w.symm (e.symm x.1, x.2)).1), (w.symm (e.symm x.1, x.2)).2) := rfl

theorem decV_conj (w : Equiv.Perm (V × Bool)) (h : DecV w) : DecV (conjW e w) := by
  obtain ⟨paint, hout, hin, hconn⟩ := h
  refine ⟨fun p => paint (e.symm p.1, p.2), fun i => hout (e.symm i), fun i => ?_, fun b => ?_⟩
  · simp only [conjW_symm_apply, Equiv.symm_apply_apply]
    exact hin (e.symm i)
  · have hmap : ∀ x y, (cGraph w paint b).Adj x y →
        (cGraph (conjW e w) (fun p => paint (e.symm p.1, p.2)) b).Adj (e x) (e y) := by
      rintro x y ⟨hxy, ⟨p, hp1, hp2, hp3⟩ | ⟨p, hp1, hp2, hp3⟩⟩
      · refine ⟨fun h => hxy (e.injective h), Or.inl ⟨(e p.1, p.2), by rw [hp1], ?_, ?_⟩⟩
        · simp [conjW_apply, hp2]
        · simpa using hp3
      · refine ⟨fun h => hxy (e.injective h), Or.inr ⟨(e p.1, p.2), by rw [hp1], ?_, ?_⟩⟩
        · simp [conjW_apply, hp2]
        · simpa using hp3
    let f : cGraph w paint b →g cGraph (conjW e w) (fun p => paint (e.symm p.1, p.2)) b :=
      ⟨e, fun h => hmap _ _ h⟩
    intro u v
    have := SimpleGraph.Reachable.map f (hconn b (e.symm u) (e.symm v))
    simpa [f] using this

theorem conjW_conjW (w : Equiv.Perm (V × Bool)) : conjW e.symm (conjW e w) = w := by
  ext x <;> simp [conjW_apply]

theorem decV_conj_iff (w : Equiv.Perm (V × Bool)) : DecV (conjW e w) ↔ DecV w :=
  ⟨fun h => by simpa [conjW_conjW] using decV_conj e.symm _ h, decV_conj e w⟩

end Conj

section Num
variable (Φ : Inst)

abbrev NN : ℕ := kk Φ + (kk Φ + nc Φ * 18)

/-- The vertex numbering. -/
def vnum : Vx Φ ≃ Fin (NN Φ) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

theorem vnum_u (v : Fin (kk Φ)) : (vnum Φ (uv Φ v)).val = v.val := by
  simp [vnum, uv]

theorem vnum_w (v : Fin (kk Φ)) : (vnum Φ (wv Φ v)).val = kk Φ + v.val := by
  simp [vnum, wv]

theorem vnum_g (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) :
    (vnum Φ (gv Φ j l r)).val = kk Φ + (kk Φ + (r.val + 3 * l.val + 18 * j.val)) := by
  have h1 : ∀ x : Fin 6 × Fin 3, (finProdFinEquiv x).val = x.2.val + 3 * x.1.val :=
    fun x => finProdFinEquiv_apply_val x
  simp [vnum, gv, h1]

/-- The port table of `Φ` on `Fin N`. -/
def wireF : Equiv.Perm (Fin (NN Φ) × Bool) := conjW (vnum Φ) (wireV Φ)

theorem loop_free (x : Vx Φ × Bool) : (wout Φ x).1 ≠ x.1 := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · simp only [wout]; split_ifs <;> simp [entry, gv, wv]
  · simp [wout, wv]
  · simp [wout, uv]
  · simp [wout, uv]
  · simp only [wout, gv, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
    intro h; exact fin3_ne_succ r h.symm
  · simp only [wout]
    split_ifs with h1 h2
    · simp only [gv, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
      intro h; have := congrArg Fin.val h; simp at this
    · have hl : l = 5 := Fin.ext (by omega)
      subst hl
      simp [entry, gv]
    · simp [wv, gv]

end Num

end P156
