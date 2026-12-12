/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.BangJensenYeo.PortTable

/-! # Decompositions of a port table on any vertex type, and the converse direction

`DecV w` is the reduction's `Decomposes` for a wire on an arbitrary vertex type. For the digraph of `Φ`,
a decomposition gives a not-all-equal assignment: the port conditions rotate the rail colours of a gadget one
rail per level, so after six levels every exit has the colour of its entry; along each chain all entries of a
variable `v` then have the colour of the first arc of `u v`; and a gadget whose three entries had one colour
`β` would leave its first-level triangle as a whole component of colour `!β`.
-/

namespace Gadgets

section Gen
variable {V : Type} (w : Equiv.Perm (V × Bool)) (paint : V × Bool → Bool)

/-- Some out-port of `i` with colour `b` leads to `j`. -/
def cArc (b : Bool) (i j : V) : Prop := ∃ p : V × Bool, p.1 = i ∧ (w p).1 = j ∧ paint p = b

/-- The undirected graph of the arcs of colour `b`. -/
def cGraph (b : Bool) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (cArc w paint b i j ∨ cArc w paint b j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `w` decomposes: a colouring of the out-ports with the two out-arcs and the two in-arcs of every
vertex of different colours, such that each colour class is connected (as an undirected graph on all
vertices). On a 2-in, 2-out digraph this is a split into two arc-disjoint Hamiltonian cycles. -/
def DecV : Prop := ∃ paint : V × Bool → Bool,
  (∀ i, paint (i, false) ≠ paint (i, true)) ∧
  (∀ i, paint (w.symm (i, false)) ≠ paint (w.symm (i, true))) ∧
  ∀ b, (cGraph w paint b).Preconnected

/-- A set closed under adjacency contains everything reachable from it. -/
theorem reach_closed {G : SimpleGraph V} {S : V → Prop} (hS : ∀ x y, S x → G.Adj x y → S y)
    {x y : V} (hx : S x) (h : G.Reachable x y) : S y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact hS _ _ ih hab

end Gen

theorem bool_eq_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

section Conv
variable (Φ : Inst) (paint : Vx Φ × Bool → Bool)
  (hout : ∀ i, paint (i, false) ≠ paint (i, true))
  (hin : ∀ i, paint ((wireV Φ).symm (i, false)) ≠ paint ((wireV Φ).symm (i, true)))

/-- Colour of the arc into vertex `(j, l, r)` through its rail in-port. -/
def ic (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : Bool := paint (win Φ (gv Φ j l r, true))

def r3 (r : Fin 3) (m : ℕ) : Fin 3 := ⟨(r.val + m) % 3, Nat.mod_lt _ (by omega)⟩

include hout hin in
/-- The rail arc out of `(j, l, r)` has the colour of the rail arc into `(j, l, r + 1)`. -/
theorem rail_out (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : paint (gv Φ j l r, true) = ic Φ paint j l (r + 1) := by
  have h1 := hout (gv Φ j l r)
  have h2 := hin (gv Φ j l (r + 1))
  change paint (win Φ (gv Φ j l (r + 1), false)) ≠ paint (win Φ (gv Φ j l (r + 1), true)) at h2
  have hw : win Φ (gv Φ j l (r + 1), false) = (gv Φ j l r, false) := by simp [win, gv]
  rw [hw] at h2
  unfold ic
  cases h3 : paint (gv Φ j l r, false) <;> cases h4 : paint (gv Φ j l r, true) <;>
    cases h5 : paint (win Φ (gv Φ j l (r + 1), true)) <;> simp_all

include hout hin in
/-- Rotation: the rail colour into level `l` on rail `r` is the entry colour of rail `r + l`. -/
theorem rot (j : Fin (nc Φ)) : ∀ (m : ℕ) (hm : m < 6) (r : Fin 3),
    ic Φ paint j ⟨m, hm⟩ r = ic Φ paint j 0 (r3 r m) := by
  intro m
  induction m with
  | zero =>
    intro _ r
    have : r3 r 0 = r := Fin.ext (by simp [r3, Nat.mod_eq_of_lt r.2])
    rw [this]
    rfl
  | succ m ih =>
    intro hm r
    have hw : win Φ (gv Φ j ⟨m + 1, hm⟩ r, true) = (gv Φ j ⟨m, by omega⟩ r, true) := by
      simp [win, gv]
    have e1 : ic Φ paint j ⟨m + 1, hm⟩ r = paint (gv Φ j ⟨m, by omega⟩ r, true) := by
      unfold ic; rw [hw]
    rw [e1, rail_out Φ paint hout hin, ih (by omega)]
    congr 1
    apply Fin.ext
    simp only [r3, Fin.val_add, Fin.val_one]
    omega

include hout hin in
/-- Exit colour equals entry colour, rail by rail. -/
theorem exit_col (j : Fin (nc Φ)) (r : Fin 3) : paint (gv Φ j 5 r, true) = ic Φ paint j 0 r := by
  rw [rail_out Φ paint hout hin]
  have := rot Φ paint hout hin j 5 (by omega) (r + 1)
  rw [show (5 : Fin 6) = ⟨5, by omega⟩ from rfl, this]
  congr 1
  apply Fin.ext
  simp only [r3, Fin.val_add, Fin.val_one]
  omega

include hout hin in
/-- Along each chain, every entry has the colour of the first arc of `u` of its variable. -/
theorem chain_col : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n →
    ic Φ paint (occJ Φ o) 0 (occR Φ o) = paint (uv Φ (vk Φ o), false) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o ho
    unfold ic
    have hw : win Φ (gv Φ (occJ Φ o) 0 (occR Φ o), true) =
        if pred Φ o < o then (exit Φ (pred Φ o), true) else (uv Φ (vk Φ o), false) := by
      simp [win, gv, occOf_JR]
    rw [hw]
    split_ifs with h
    · unfold exit
      rw [exit_col Φ paint hout hin, ih (pred Φ o).val (by omega) (pred Φ o) rfl]
      rw [(vk_inj Φ).mpr (var_pred Φ o)]
    · rfl

end Conv

end Gadgets
