/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.BangJensenYeo.Converse

/-! # The gadget's colour paths (finite facts, by `decide`)

For entry colours `e` of one gadget, the colouring of the forward direction gives the rail arc out of `(l, r)`
the colour `e (r + l + 1)` and the triangle arc the opposite colour. `nxb e b x` is the end of the `b`-coloured
arc leaving `x` inside the gadget (none at an exit). Following it from the entries covers the gadget, and the
path from entry `r` ends at exit `r` (Bang-Jensen and Yeo's properties (i) and (ii)).
-/

namespace Gadgets

def nxb (e : Fin 3 → Bool) (b : Bool) (x : Fin 6 × Fin 3) : Option (Fin 6 × Fin 3) :=
  if e (r3 x.2 (x.1.val + 1)) = b then
    (if h : x.1.val < 5 then some (⟨x.1.val + 1, by omega⟩, x.2) else none)
  else some (x.1, x.2 + 1)

def walk (e : Fin 3 → Bool) (b : Bool) : ℕ → Fin 6 × Fin 3 → List (Fin 6 × Fin 3)
  | 0, x => [x]
  | n + 1, x => x :: (match nxb e b x with
    | none => []
    | some y => walk e b n y)

/-- Inside one gadget with entry colours `e`, the colour-`b` walk from an entry `(0, r)` with `e r = b`
reaches the exit `(5, r)`. -/
theorem gF1 : ∀ e : Fin 3 → Bool, ∀ b : Bool, ∀ r : Fin 3, e r = b → ((5 : Fin 6), r) ∈ walk e b 18 (0, r) := by
  decide

/-- If the entry colours `e` are not all equal, then for each colour `b` every vertex of the gadget lies
on the colour-`b` walk from some entry `r` with `e r = b`. -/
theorem gF2 : ∀ e : Fin 3 → Bool, ¬ (e 0 = e 1 ∧ e 1 = e 2) → ∀ b : Bool, ∀ x : Fin 6 × Fin 3,
    ∃ r : Fin 3, e r = b ∧ x ∈ walk e b 18 (0, r) := by
  decide

/-- Soundness of walks: every vertex of a walk is reachable from its start along arcs given by `nxb`. -/
theorem walk_reach {V : Type} {G : SimpleGraph V} (f : Fin 6 × Fin 3 → V) (e : Fin 3 → Bool) (b : Bool)
    (hadj : ∀ x y, nxb e b x = some y → G.Adj (f x) (f y)) :
    ∀ (n : ℕ) (s x : Fin 6 × Fin 3), x ∈ walk e b n s → G.Reachable (f s) (f x) := by
  intro n
  induction n with
  | zero =>
    intro s x hx
    simp only [walk, List.mem_singleton] at hx
    subst hx
    exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    intro s x hx
    simp only [walk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact SimpleGraph.Reachable.rfl
    · cases hn : nxb e b s with
      | none => rw [hn] at hx; simp at hx
      | some y =>
        rw [hn] at hx
        exact (hadj s y hn).reachable.trans (ih y x hx)

end Gadgets
