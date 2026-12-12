/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.BangJensenYeo.Rotation

/-! # A decomposition gives a not-all-equal assignment -/

namespace Gadgets

section Conv2
variable (Φ : Inst) (paint : Vx Φ × Bool → Bool)
  (hout : ∀ i, paint (i, false) ≠ paint (i, true))
  (hin : ∀ i, paint ((wireV Φ).symm (i, false)) ≠ paint ((wireV Φ).symm (i, true)))

theorem var_occOf (j : Fin (nc Φ)) (r : Fin 3) :
    var Φ (occOf Φ j r) = ![(Φ.clauses.get j).1, (Φ.clauses.get j).2.1, (Φ.clauses.get j).2.2] r := by
  simp [var, occOf]

include hout hin in
/-- A gadget whose three entries have one colour `β` leaves its first-level triangle as a whole
component of colour `!β`. -/
theorem not_all_eq (hconn : ∀ b, (cGraph (wireV Φ) paint b).Preconnected) (j : Fin (nc Φ)) (β : Bool)
    (h0 : ic Φ paint j 0 0 = β) (h1 : ic Φ paint j 0 1 = β) (h2 : ic Φ paint j 0 2 = β) : False := by
  have hic : ∀ r : Fin 3, ic Φ paint j 0 r = β := by
    intro r; fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have hrail : ∀ r : Fin 3, paint (gv Φ j 0 r, true) = β := by
    intro r; rw [rail_out Φ paint hout hin]; exact hic _
  have htri : ∀ r : Fin 3, paint (gv Φ j 0 r, false) = !β := by
    intro r
    have := hout (gv Φ j 0 r)
    rw [hrail r] at this
    cases β <;> simp_all
  have hclosed : ∀ x y, (∃ r, x = gv Φ j 0 r) → (cGraph (wireV Φ) paint (!β)).Adj x y →
      ∃ r, y = gv Φ j 0 r := by
    rintro x y ⟨r, rfl⟩ ⟨_, ⟨p, hp1, hp2, hp3⟩ | ⟨p, hp1, hp2, hp3⟩⟩
    · rcases p with ⟨x', c⟩
      simp only at hp1
      subst hp1
      cases c
      · refine ⟨r + 1, ?_⟩
        rw [← hp2]
        simp [wireV, wout, gv]
      · rw [hrail r] at hp3
        cases β <;> simp at hp3
    · obtain ⟨q, hq⟩ : ∃ q, (wireV Φ) p = q := ⟨_, rfl⟩
      rcases q with ⟨x', c⟩
      rw [hq] at hp2
      simp only at hp2
      subst hp2
      have hp : p = win Φ (gv Φ j 0 r, c) := by
        rw [← hq]
        exact ((wireV Φ).symm_apply_apply p).symm
      cases c
      · refine ⟨r - 1, ?_⟩
        rw [← hp1, hp]
        simp [win, gv]
      · rw [hp] at hp3
        have := hic r
        unfold ic at this
        rw [this] at hp3
        cases β <;> simp at hp3
  have hreach := hconn (!β) (gv Φ j 0 0) (uv Φ 0)
  obtain ⟨r, hr⟩ := reach_closed hclosed ⟨0, rfl⟩ hreach
  simp [uv, gv] at hr

theorem ic_occ (j : Fin (nc Φ)) (r : Fin 3)
    (hc : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n →
      ic Φ paint (occJ Φ o) 0 (occR Φ o) = paint (uv Φ (vk Φ o), false)) :
    ic Φ paint j 0 r = paint (uv Φ (Fin.castLE (Nat.le_add_right _ 2) (var Φ (occOf Φ j r))), false) := by
  have := hc _ (occOf Φ j r) rfl
  rwa [occJ_of, occR_of] at this

end Conv2

/-- The converse direction of Theorem 2.1. -/
theorem dec_feasible (Φ : Inst) (h : DecV (wireV Φ)) : Φ.Feasible := by
  obtain ⟨paint, hout, hin, hconn⟩ := h
  have hc := chain_col Φ paint hout hin
  refine ⟨fun x => paint (uv Φ (Fin.castLE (Nat.le_add_right _ 2) x), false), fun c hc' => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc'
  rintro ⟨e1, e2⟩
  have i0 := ic_occ Φ paint j 0 hc
  have i1 := ic_occ Φ paint j 1 hc
  have i2 := ic_occ Φ paint j 2 hc
  rw [var_occOf] at i0 i1 i2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at i0 i1 i2
  exact not_all_eq Φ paint hout hin hconn j _ i0 (i1.trans e1.symm) (i2.trans (e1.trans e2).symm)

end Gadgets
