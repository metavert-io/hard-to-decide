/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.BangJensenYeo.GadgetPaths

/-! # A not-all-equal assignment gives a decomposition

Colour `true` holds the arc `w v → u (v + 1)`, the chain of every true variable and the direct arc `u v → w v` of
every false variable; inside gadget `j` (entry colours `e`), the rail arc out of `(l, r)` has colour `e (r + l + 1)`
and the triangle arc the other colour. Colour `false` is the rest.
-/

namespace Gadgets

section Fwd
variable (Φ : Inst) (τ : Fin Φ.numVars → Bool)

/-- The value of variable `v` under `τ` (the two added variables are `false`). -/
def tk (v : Fin (kk Φ)) : Bool := if h : v.val < Φ.numVars then τ ⟨v.val, h⟩ else false

theorem tk_vk (o : Fin (nc Φ * 3)) : tk Φ τ (vk Φ o) = τ (var Φ o) := by
  simp [tk, vk]

def ge (j : Fin (nc Φ)) (s : Fin 3) : Bool := tk Φ τ (vk Φ (occOf Φ j s))

/-- The colouring built from an assignment `τ` (described in the module docstring). -/
def fpaint : Vx Φ × Bool → Bool
  | (Sum.inl v, c) => if c then !tk Φ τ v else tk Φ τ v
  | (Sum.inr (Sum.inl _), c) => !c
  | (Sum.inr (Sum.inr (j, l, r)), c) =>
      if c then ge Φ τ j (r3 r (l.val + 1)) else !ge Φ τ j (r3 r (l.val + 1))

theorem r3_six (r : Fin 3) : r3 r 6 = r := Fin.ext (by simp [r3]; omega)

theorem fpaint_exit (o : Fin (nc Φ * 3)) : fpaint Φ τ (exit Φ o, true) = tk Φ τ (vk Φ o) := by
  show ge Φ τ (occJ Φ o) (r3 (occR Φ o) ((5 : Fin 6).val + 1)) = _
  rw [show (5 : Fin 6).val + 1 = 6 from rfl, r3_six]
  unfold ge
  rw [occOf_JR]

theorem fin3_ne_succ : ∀ r : Fin 3, r ≠ r + 1 := by decide

theorem f_out (i : Vx Φ) : fpaint Φ τ (i, false) ≠ fpaint Φ τ (i, true) := by
  rcases i with v | v | ⟨j, l, r⟩ <;> simp [fpaint]

theorem f_in (i : Vx Φ) :
    fpaint Φ τ ((wireV Φ).symm (i, false)) ≠ fpaint Φ τ ((wireV Φ).symm (i, true)) := by
  change fpaint Φ τ (win Φ (i, false)) ≠ fpaint Φ τ (win Φ (i, true))
  rcases i with v | v | ⟨j, l, r⟩
  · simp [win, wv, fpaint]
  · simp only [win]
    split_ifs with h
    · rw [fpaint_exit, (max_occK Φ h).1]
      simp [uv, fpaint]
    · simp [uv, fpaint]
  · have hr : r3 (r - 1) (l.val + 1) = r3 r l.val := Fin.ext (by
      simp only [r3, Fin.val_sub, Fin.val_one]
      omega)
    simp only [win]
    split_ifs with h1 h2
    · simp only [gv, fpaint, if_true, if_false, hr]
      rw [show (l.val - 1 + 1) = l.val by omega]
      simp
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      rw [fpaint_exit, (vk_inj Φ).mpr (var_pred Φ _)]
      have hr0 : r3 (r - 1) ((0 : Fin 6).val + 1) = r := Fin.ext (by
        simp only [r3, Fin.val_sub, Fin.val_one, Fin.val_zero]
        omega)
      show (!ge Φ τ j (r3 (r - 1) ((0 : Fin 6).val + 1))) ≠ _
      rw [hr0]
      unfold ge
      simp
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hr0 : r3 (r - 1) ((0 : Fin 6).val + 1) = r := Fin.ext (by
        simp only [r3, Fin.val_sub, Fin.val_one, Fin.val_zero]
        omega)
      show (!ge Φ τ j (r3 (r - 1) ((0 : Fin 6).val + 1))) ≠ tk Φ τ (vk Φ (occOf Φ j r))
      rw [hr0]
      unfold ge
      simp

variable {Φ τ}

theorem fadj (b : Bool) (p : Vx Φ × Bool) (hp : fpaint Φ τ p = b) (hne : p.1 ≠ (wout Φ p).1) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Adj p.1 (wout Φ p).1 :=
  ⟨hne, Or.inl ⟨p, rfl, rfl, hp⟩⟩

theorem gadj (b : Bool) (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) (y : Fin 6 × Fin 3)
    (h : nxb (ge Φ τ j) b (l, r) = some y) :
    (cGraph (wireV Φ) (fpaint Φ τ) b).Adj (gv Φ j l r) (gv Φ j y.1 y.2) := by
  unfold nxb at h
  dsimp only at h
  by_cases h1 : ge Φ τ j (r3 r (l.val + 1)) = b
  · rw [if_pos h1] at h
    by_cases h2 : l.val < 5
    · rw [dif_pos h2] at h
      cases h
      have hne : (gv Φ j l r) ≠ (wout Φ (gv Φ j l r, true)).1 := by
        simp only [gv, wout, dif_pos h2, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
        intro he
        have := congrArg Fin.val he
        simp at this
      have := fadj (τ := τ) b (gv Φ j l r, true) (by simp [gv, fpaint, h1]) hne
      simpa [gv, wout, h2] using this
    · rw [dif_neg h2] at h
      cases h
  · rw [if_neg h1] at h
    cases h
    have hne : (gv Φ j l r) ≠ (wout Φ (gv Φ j l r, false)).1 := by
      simp only [gv, wout, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact fin3_ne_succ r
    have hp : fpaint Φ τ (gv Φ j l r, false) = b := by
      show (!ge Φ τ j (r3 r (l.val + 1))) = b
      cases hb : ge Φ τ j (r3 r (l.val + 1)) <;> cases b <;> simp_all
    have := fadj (τ := τ) b (gv Φ j l r, false) hp hne
    simpa [gv, wout] using this

/-- If the variable of occurrence `o` has value `b`, the colour-`b` class joins the start `u v` of its
chain to the entry and to the exit of the gadget of `o`. -/
theorem chain_reach (b : Bool) : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n → tk Φ τ (vk Φ o) = b →
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ (vk Φ o)) (entry Φ o) ∧
    (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ (vk Φ o)) (exit Φ o) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o ho hb
    have hent : (cGraph (wireV Φ) (fpaint Φ τ) b).Reachable (uv Φ (vk Φ o)) (entry Φ o) := by
      by_cases hf : pred Φ o < o
      · have hv : vk Φ (pred Φ o) = vk Φ o := (vk_inj Φ).mpr (var_pred Φ o)
        obtain ⟨-, h2⟩ := ih (pred Φ o).val (by omega) (pred Φ o) rfl (by rw [hv]; exact hb)
        rw [hv] at h2
        have hs : succ Φ (pred Φ o) = o := succ_pred Φ o
        have hw : (wout Φ (exit Φ (pred Φ o), true)).1 = entry Φ o := by
          simp [exit, gv, wout, occOf_JR, hs, hf, entry]
        have ha := fadj (τ := τ) b (exit Φ (pred Φ o), true) (by rw [fpaint_exit, hv]; exact hb)
          (by rw [hw]; simp [exit, entry, gv])
        rw [hw] at ha
        exact h2.trans ha.reachable
      · have hn : (occK Φ (vk Φ o)).Nonempty := ⟨o, mem_occK Φ o⟩
        have ha := fadj (τ := τ) b (uv Φ (vk Φ o), false) (by simp [uv, fpaint, hb])
          (by simp [uv, wout, hn, entry, gv])
        have hw : (wout Φ (uv Φ (vk Φ o), false)).1 = entry Φ o := by
          simp only [uv, wout, hn, dif_pos, eq_min_occK Φ o hf]
        rw [hw] at ha
        exact ha.reachable
    refine ⟨hent, hent.trans ?_⟩
    have hj := gF1 (ge Φ τ (occJ Φ o)) b (occR Φ o) (by unfold ge; rw [occOf_JR]; exact hb)
    have := walk_reach (G := cGraph (wireV Φ) (fpaint Φ τ) b) (fun x => gv Φ (occJ Φ o) x.1 x.2)
      (ge Φ τ (occJ Φ o)) b (fun x y h => gadj b (occJ Φ o) x.1 x.2 y h) 18 _ _ hj
    exact this

end Fwd

end Gadgets
