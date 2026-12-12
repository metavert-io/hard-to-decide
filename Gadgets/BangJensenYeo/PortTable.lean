/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.MonotoneNAE

/-! # The digraph of Bang-Jensen and Yeo (TCS 438 (2012), Theorem 2.1), as a port table

For a monotone not-all-equal 3-SAT instance `Φ` with `n` variables and `p` clauses: `k = n + 2` variables (the last
two occur nowhere), vertices `u v`, `w v` (`v < k`) and, for each clause `j`, the gadget `H(x, y, z)` of 18 vertices
`(j, l, r)` (level `l < 6`, rail `r < 3`). Out-port `false` of a gadget vertex is its triangle arc
`(j, l, r) → (j, l, r + 1)`; out-port `true` is its rail arc `(j, l, r) → (j, l + 1, r)`, and at level 5 the chain
arc to the entry `(j', 0, r')` of the next occurrence of the same variable, or to `w` of that variable after its
last occurrence. `u v` starts the chain of `v` (or goes straight to `w v` if `v` never occurs) and has a second arc
to `w v`; `w v` has arcs to `u (v + 1)` and `u (v - 1)`.
-/

namespace Gadgets

section D
variable (Φ : Inst)

/-- The number of variables of the digraph: those of `Φ` and two unused ones. -/
abbrev kk : ℕ := Φ.numVars + 2

/-- Vertices of the digraph: `u v` and `w v` for each variable `v < k`, and the gadget vertices
`(j, l, r)` (clause `j`, level `l < 6`, rail `r < 3`). -/
abbrev Vx := Fin (kk Φ) ⊕ Fin (kk Φ) ⊕ (Fin (nc Φ) × Fin 6 × Fin 3)

def occJ (o : Fin (nc Φ * 3)) : Fin (nc Φ) := (finProdFinEquiv.symm o).1
def occR (o : Fin (nc Φ * 3)) : Fin 3 := (finProdFinEquiv.symm o).2
def occOf (j : Fin (nc Φ)) (r : Fin 3) : Fin (nc Φ * 3) := finProdFinEquiv (j, r)

def gv (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : Vx Φ := Sum.inr (Sum.inr (j, l, r))
def uv (v : Fin (kk Φ)) : Vx Φ := Sum.inl v
def wv (v : Fin (kk Φ)) : Vx Φ := Sum.inr (Sum.inl v)

/-- The entry vertex `(j, 0, r)` of the gadget of occurrence `o` (role `r` of clause `j`). -/
def entry (o : Fin (nc Φ * 3)) : Vx Φ := gv Φ (occJ Φ o) 0 (occR Φ o)
/-- The exit vertex `(j, 5, r)` of the gadget of occurrence `o`. -/
def exit (o : Fin (nc Φ * 3)) : Vx Φ := gv Φ (occJ Φ o) 5 (occR Φ o)

/-- The variable of an occurrence, as a variable of the digraph. -/
def vk (o : Fin (nc Φ * 3)) : Fin (kk Φ) := Fin.castLE (Nat.le_add_right _ 2) (var Φ o)

def occK (v : Fin (kk Φ)) : Finset (Fin (nc Φ * 3)) := Finset.univ.filter (fun o => vk Φ o = v)

/-- Out-port to in-port. -/
def wout : Vx Φ × Bool → Vx Φ × Bool
  | (Sum.inr (Sum.inr (j, l, r)), false) => (gv Φ j l (r + 1), false)
  | (Sum.inr (Sum.inr (j, l, r)), true) =>
      if h : l.val < 5 then (gv Φ j ⟨l.val + 1, by omega⟩ r, true)
      else if occOf Φ j r < succ Φ (occOf Φ j r) then (entry Φ (succ Φ (occOf Φ j r)), true)
      else (wv Φ (vk Φ (occOf Φ j r)), false)
  | (Sum.inl v, false) =>
      if h : (occK Φ v).Nonempty then (entry Φ ((occK Φ v).min' h), true) else (wv Φ v, false)
  | (Sum.inl v, true) => (wv Φ v, true)
  | (Sum.inr (Sum.inl v), false) => (uv Φ (v + 1), false)
  | (Sum.inr (Sum.inl v), true) => (uv Φ (v - 1), true)

/-- In-port to out-port. -/
def win : Vx Φ × Bool → Vx Φ × Bool
  | (Sum.inr (Sum.inr (j, l, r)), false) => (gv Φ j l (r - 1), false)
  | (Sum.inr (Sum.inr (j, l, r)), true) =>
      if h : 0 < l.val then (gv Φ j ⟨l.val - 1, by omega⟩ r, true)
      else if pred Φ (occOf Φ j r) < occOf Φ j r then (exit Φ (pred Φ (occOf Φ j r)), true)
      else (uv Φ (vk Φ (occOf Φ j r)), false)
  | (Sum.inr (Sum.inl v), false) =>
      if h : (occK Φ v).Nonempty then (exit Φ ((occK Φ v).max' h), true) else (uv Φ v, false)
  | (Sum.inr (Sum.inl v), true) => (uv Φ v, true)
  | (Sum.inl v, false) => (wv Φ (v - 1), false)
  | (Sum.inl v, true) => (wv Φ (v + 1), true)

/-! ### Occurrences -/

theorem occOf_JR (o : Fin (nc Φ * 3)) : occOf Φ (occJ Φ o) (occR Φ o) = o :=
  finProdFinEquiv.apply_symm_apply o

theorem occJ_of (j : Fin (nc Φ)) (r : Fin 3) : occJ Φ (occOf Φ j r) = j := by
  simp [occOf, occJ]

theorem occR_of (j : Fin (nc Φ)) (r : Fin 3) : occR Φ (occOf Φ j r) = r := by
  simp [occOf, occR]

theorem vk_inj {o o' : Fin (nc Φ * 3)} : vk Φ o = vk Φ o' ↔ var Φ o = var Φ o' := by
  constructor
  · intro h; exact Fin.castLE_injective _ h
  · intro h; simp [vk, h]

theorem mem_occK (o : Fin (nc Φ * 3)) : o ∈ occK Φ (vk Φ o) := by simp [occK]

/-- `o` is the last occurrence of its variable iff it does not precede its cyclic successor. -/
theorem last_iff (o : Fin (nc Φ * 3)) :
    ¬ o < succ Φ o ↔ ∀ o', var Φ o' = var Φ o → o' ≤ o := by
  constructor
  · intro h o' ho'
    by_contra hc
    push Not at hc
    apply h
    have hn : (aft Φ (var Φ o) o).Nonempty := ⟨o', by simp [aft, hc, ho']⟩
    simp only [succ, succx, hn, dif_pos]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2.1
  · intro h hlt
    have := h (succ Φ o) (var_succ Φ o)
    exact absurd hlt (not_lt.mpr this)

/-- `o` is the first occurrence of its variable iff its cyclic predecessor does not precede it. -/
theorem first_iff (o : Fin (nc Φ * 3)) :
    ¬ pred Φ o < o ↔ ∀ o', var Φ o' = var Φ o → o ≤ o' := by
  constructor
  · intro h o' ho'
    by_contra hc
    push Not at hc
    exact h (pred_lt Φ o ⟨o', hc, ho'⟩)
  · intro h hlt
    have := h (pred Φ o) (var_pred Φ o)
    exact absurd hlt (not_lt.mpr this)

theorem max_occK {v : Fin (kk Φ)} (h : (occK Φ v).Nonempty) :
    vk Φ ((occK Φ v).max' h) = v ∧ ¬ (occK Φ v).max' h < succ Φ ((occK Φ v).max' h) := by
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
  refine ⟨hm.2, (last_iff Φ _).mpr fun o' ho' => ?_⟩
  apply Finset.le_max'
  simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hm.2]
  exact (vk_inj Φ).mpr ho'

theorem min_occK {v : Fin (kk Φ)} (h : (occK Φ v).Nonempty) :
    vk Φ ((occK Φ v).min' h) = v ∧ ¬ pred Φ ((occK Φ v).min' h) < (occK Φ v).min' h := by
  have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
  refine ⟨hm.2, (first_iff Φ _).mpr fun o' ho' => ?_⟩
  apply Finset.min'_le
  simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hm.2]
  exact (vk_inj Φ).mpr ho'

theorem eq_max_occK (o : Fin (nc Φ * 3)) (h : ¬ o < succ Φ o) :
    (occK Φ (vk Φ o)).max' ⟨o, mem_occK Φ o⟩ = o := by
  apply le_antisymm
  · apply Finset.max'_le
    intro o' ho'
    simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and] at ho'
    exact (last_iff Φ o).mp h o' ((vk_inj Φ).mp ho')
  · exact Finset.le_max' _ _ (mem_occK Φ o)

theorem eq_min_occK (o : Fin (nc Φ * 3)) (h : ¬ pred Φ o < o) :
    (occK Φ (vk Φ o)).min' ⟨o, mem_occK Φ o⟩ = o := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (mem_occK Φ o)
  · apply Finset.le_min'
    intro o' ho'
    simp only [occK, Finset.mem_filter, Finset.mem_univ, true_and] at ho'
    exact (first_iff Φ o).mp h o' ((vk_inj Φ).mp ho')

/-! ### The wire is a permutation -/

theorem win_wout (x : Vx Φ × Bool) : win Φ (wout Φ x) = x := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · -- u v, port false
    simp only [wout]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := min_occK Φ h
      simp only [entry, gv, win, Fin.val_zero, lt_irrefl, dif_neg, not_false_eq_true, occOf_JR, h2,
        if_false, h1, uv]
    · simp [win, wv, h, uv]
  · simp [wout, win, wv, uv]
  · simp [wout, win, uv, wv]
  · simp [wout, win, uv, wv]
  · simp [wout, win, gv]
  · simp only [wout]
    split_ifs with h1 h2
    · simp only [win, gv]
      rw [dif_pos (by simp)]
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, true_and]
      exact Fin.ext (by simp)
    · have hl : l = 5 := by omega
      subst hl
      have hp : pred Φ (succ Φ (occOf Φ j r)) = occOf Φ j r := pred_succ Φ _
      simp only [entry, gv, win, Fin.val_zero, lt_irrefl, dif_neg, not_false_eq_true, occOf_JR, hp, h2,
        if_true, exit, occJ_of, occR_of]
    · have hl : l = 5 := by omega
      subst hl
      have hn : (occK Φ (vk Φ (occOf Φ j r))).Nonempty := ⟨_, mem_occK Φ _⟩
      simp only [wv, win, hn, dif_pos, eq_max_occK Φ _ h2, exit, occJ_of, occR_of]
      rfl

theorem wout_win (x : Vx Φ × Bool) : wout Φ (win Φ x) = x := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · simp [win, wout, wv, uv]
  · simp [win, wout, wv, uv]
  · -- w v, port false
    simp only [win]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := max_occK Φ h
      have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
      simp only [exit, gv, wout, dif_neg h5, occOf_JR, h2, if_false, h1, wv]
    · simp [wout, uv, h, wv]
  · simp [win, wout, uv, wv]
  · simp [win, wout, gv]
  · simp only [win]
    split_ifs with h1 h2
    · simp only [wout, gv]
      rw [dif_pos (show l.val - 1 < 5 by omega)]
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, true_and]
      exact Fin.ext (by simp; omega)
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hs : succ Φ (pred Φ (occOf Φ j r)) = occOf Φ j r := succ_pred Φ _
      have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
      simp only [exit, gv, wout, dif_neg h5, occOf_JR, hs, h2, if_true, entry, occJ_of, occR_of]
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hn : (occK Φ (vk Φ (occOf Φ j r))).Nonempty := ⟨_, mem_occK Φ _⟩
      simp only [uv, wout, hn, dif_pos, eq_min_occK Φ _ h2, entry, occJ_of, occR_of]
      rfl

/-- The wire of the digraph, on its own vertex type. -/
def wireV : Equiv.Perm (Vx Φ × Bool) := ⟨wout Φ, win Φ, win_wout Φ, wout_win Φ⟩

end D

end Gadgets
