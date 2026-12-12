/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Mathlib

/-!
# Monotone not-all-equal 3-SAT

Instances `Inst` (clauses are triples of variables; a variable may repeat inside a clause) and their
satisfiability `Inst.Feasible` (some assignment makes no clause all-equal); the cyclic order of the
occurrences of each variable (`succ`, `pred`, with `pred_succ`, `succ_pred`); and the reduction from
3-SAT, `toM`, with `toM_iff : (toM F).Feasible ↔ F.Sat`. `Inst` and `S3` have the fields of PaperLib's
`MNAE3SATInstance` and `ThreeSATInstance`.
-/

namespace Gadgets

/-- Local copy of PaperLib's `MNAE3SATInstance` (same fields, same satisfaction). -/
structure Inst where
  numVars : ℕ
  clauses : List (Fin numVars × Fin numVars × Fin numVars)

/-- Not-all-equal satisfiability: some assignment gives no clause three equal values. -/
def Inst.Feasible (Φ : Inst) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)

/-! ## Occurrences and the ring order -/

section Ring
variable (Φ : Inst)

abbrev nc : ℕ := Φ.clauses.length

/-- Variable of occurrence `o = r + 3 j` (role `r` of clause `j`). -/
def var (o : Fin (nc Φ * 3)) : Fin Φ.numVars :=
  let p := finProdFinEquiv.symm o
  let c := Φ.clauses.get p.1
  ![c.1, c.2.1, c.2.2] p.2

/-- Occurrences of variable `x` after `o`. -/
def aft (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
  Finset.univ.filter (fun o' => o < o' ∧ var Φ o' = x)
def bef (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
  Finset.univ.filter (fun o' => o' < o ∧ var Φ o' = x)
def occ (x : Fin Φ.numVars) : Finset (Fin (nc Φ * 3)) := Finset.univ.filter (fun o' => var Φ o' = x)

def succx (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
  if h : (aft Φ x o).Nonempty then (aft Φ x o).min' h
  else if h' : (occ Φ x).Nonempty then (occ Φ x).min' h' else o

def predx (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
  if h : (bef Φ x o).Nonempty then (bef Φ x o).max' h
  else if h' : (occ Φ x).Nonempty then (occ Φ x).max' h' else o

/-- The next occurrence of the same variable, cyclically. -/
def succ (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := succx Φ (var Φ o) o
/-- The previous occurrence of the same variable, cyclically. -/
def pred (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := predx Φ (var Φ o) o

theorem mem_occ (o : Fin (nc Φ * 3)) : o ∈ occ Φ (var Φ o) := by simp [occ]

theorem var_succx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (succx Φ x o) = x := by
  unfold succx
  split_ifs with h h'
  · exact (Finset.mem_filter.mp (Finset.min'_mem (aft Φ x o) h)).2.2
  · exact (Finset.mem_filter.mp (Finset.min'_mem (occ Φ x) h')).2
  · exact hx

theorem var_predx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (predx Φ x o) = x := by
  unfold predx
  split_ifs with h h'
  · exact (Finset.mem_filter.mp (Finset.max'_mem (bef Φ x o) h)).2.2
  · exact (Finset.mem_filter.mp (Finset.max'_mem (occ Φ x) h')).2
  · exact hx

theorem var_succ (o : Fin (nc Φ * 3)) : var Φ (succ Φ o) = var Φ o := var_succx Φ _ o rfl
theorem var_pred (o : Fin (nc Φ * 3)) : var Φ (pred Φ o) = var Φ o := var_predx Φ _ o rfl

theorem predx_succx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : predx Φ x (succx Φ x o) = o := by
  have ho : o ∈ occ Φ x := by simp [occ, hx]
  have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
  by_cases h1 : (aft Φ x o).Nonempty
  · have hs : succx Φ x o = (aft Φ x o).min' h1 := by simp [succx, h1]
    have hm := Finset.mem_filter.mp ((Finset.min'_mem (aft Φ x o) h1))
    have hb : (bef Φ x (succx Φ x o)).Nonempty := ⟨o, by
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
    simp only [predx, hb, dif_pos]
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_contra hc
      push Not at hc
      have := Finset.min'_le (aft Φ x o) y (by simp [aft, hc, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
    · apply Finset.le_max'
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
  · have hs : succx Φ x o = (occ Φ x).min' hne := by simp [succx, h1, hne]
    have hb : ¬ (bef Φ x (succx Φ x o)).Nonempty := by
      rintro ⟨y, hy⟩
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have := Finset.min'_le (occ Φ x) y (by simp [occ, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
    simp only [predx, hb, hne, dif_neg, dif_pos, not_false_eq_true]
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      by_contra hc
      push Not at hc
      exact h1 ⟨y, by simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩
    · exact Finset.le_max' _ _ ho

theorem succx_predx (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : succx Φ x (predx Φ x o) = o := by
  have ho : o ∈ occ Φ x := by simp [occ, hx]
  have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
  by_cases h1 : (bef Φ x o).Nonempty
  · have hs : predx Φ x o = (bef Φ x o).max' h1 := by simp [predx, h1]
    have hm := Finset.mem_filter.mp ((Finset.max'_mem (bef Φ x o) h1))
    have hb : (aft Φ x (predx Φ x o)).Nonempty := ⟨o, by
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
    simp only [succx, hb, dif_pos]
    apply le_antisymm
    · apply Finset.min'_le
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
    · apply Finset.le_min'
      intro y hy
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_contra hc
      push Not at hc
      have := Finset.le_max' (bef Φ x o) y (by simp [bef, hc, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
  · have hs : predx Φ x o = (occ Φ x).max' hne := by simp [predx, h1, hne]
    have hb : ¬ (aft Φ x (predx Φ x o)).Nonempty := by
      rintro ⟨y, hy⟩
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have := Finset.le_max' (occ Φ x) y (by simp [occ, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
    simp only [succx, hb, hne, dif_neg, dif_pos, not_false_eq_true]
    apply le_antisymm
    · exact Finset.min'_le _ _ ho
    · apply Finset.le_min'
      intro y hy
      by_contra hc
      push Not at hc
      exact h1 ⟨y, by simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩

/-- `pred` undoes `succ`: together they permute the occurrences of each variable cyclically. -/
theorem pred_succ (o : Fin (nc Φ * 3)) : pred Φ (succ Φ o) = o := by
  unfold pred
  rw [var_succ]
  exact predx_succx Φ _ o rfl

/-- `succ` undoes `pred`. -/
theorem succ_pred (o : Fin (nc Φ * 3)) : succ Φ (pred Φ o) = o := by
  unfold succ
  rw [var_pred]
  exact succx_predx Φ _ o rfl

theorem pred_lt (o : Fin (nc Φ * 3)) (h : ∃ o', o' < o ∧ var Φ o' = var Φ o) : pred Φ o < o := by
  have hn : (bef Φ (var Φ o) o).Nonempty := by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by simp [bef, hy]⟩
  simp only [pred, predx, hn, dif_pos]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2.1

end Ring

end Gadgets

/-! 3-SAT to monotone not-all-equal 3-SAT. -/

/-! # 3-SAT to monotone not-all-equal 3-SAT (repeated variables in a clause are allowed by our gadget)

For a 3-CNF `F` with `n` variables and `m` clauses: variables `P x`, `N x` (`x < n`), `Y j`, `Y' j` (`j < m`), `Z`;
clauses `(P x, N x, N x)` (so `N x = ¬ P x`), `(Y j, Y' j, Y' j)` (so `Y' j = ¬ Y j`), and for the clause
`l1 ∨ l2 ∨ l3`: `(l1, l2, Y j)` and `(Y' j, l3, Z)`, where a literal `(x, true)` is `P x` and `(x, false)` is `N x`.
-/

namespace Gadgets


/-- Local copy of PaperLib's `ThreeSATInstance` (same fields and satisfaction). -/
structure S3 where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

/-- Satisfiability: some assignment makes at least one literal true in every clause. -/
def S3.Sat (F : S3) : Prop :=
  ∃ τ : Fin F.numVars → Bool, ∀ c ∈ F.clauses, τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

section
variable (F : S3)

abbrev nv : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1

def mP (x : Fin F.numVars) : Fin (nv F) := ⟨x.val, by unfold nv; omega⟩
def vN (x : Fin F.numVars) : Fin (nv F) := ⟨F.numVars + x.val, by unfold nv; omega⟩
def vY (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + j.val, by unfold nv; omega⟩
def vY' (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + F.clauses.length + j.val, by unfold nv; omega⟩
def vZ : Fin (nv F) := ⟨2 * F.numVars + 2 * F.clauses.length, by unfold nv; omega⟩
def vL (l : Fin F.numVars × Bool) : Fin (nv F) := if l.2 then mP F l.1 else vN F l.1

/-- The three clauses produced for clause `j`. -/
def cl3 (j : Fin F.clauses.length) : List (Fin (nv F) × Fin (nv F) × Fin (nv F)) :=
  [(vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j),
   (vY' F j, vL F (F.clauses.get j).2.2, vZ F), (vY F j, vY' F j, vY' F j)]

/-- The monotone not-all-equal 3-SAT instance of a 3-CNF `F` (the clauses are listed above). -/
def toM : Inst where
  numVars := nv F
  clauses := (List.finRange F.numVars).map (fun x => (mP F x, vN F x, vN F x)) ++
    (List.finRange F.clauses.length).flatMap (cl3 F)

end

/-- Not-all-equal is invariant under negating everything. -/
theorem nae_not {a b c : Bool} : ¬ ((!a) = (!b) ∧ (!b) = (!c)) ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem mem_cl3 (F : S3) (j : Fin F.clauses.length) {c} (hc : c ∈ cl3 F j) : c ∈ (toM F).clauses :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩)

theorem mem_cons (F : S3) (x : Fin F.numVars) : (mP F x, vN F x, vN F x) ∈ (toM F).clauses :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)

theorem toM_sound (F : S3) (h : (toM F).Feasible) : F.Sat := by
  obtain ⟨σ0, hσ0⟩ := h
  -- normalise `Z` to `false`
  obtain ⟨σ, hσ, hz⟩ : ∃ σ : Fin (nv F) → Bool,
      (∀ c ∈ (toM F).clauses, ¬ (σ c.1 = σ c.2.1 ∧ σ c.2.1 = σ c.2.2)) ∧ σ (vZ F) = false := by
    by_cases hz : σ0 (vZ F) = false
    · exact ⟨σ0, hσ0, hz⟩
    · exact ⟨fun v => !σ0 v, fun c hc => nae_not.mpr (hσ0 c hc), by simpa using hz⟩
  have hN : ∀ x, σ (vN F x) = !σ (mP F x) := by
    intro x
    have := hσ _ (mem_cons F x)
    revert this; cases σ (mP F x) <;> cases σ (vN F x) <;> simp
  have hL : ∀ l : Fin F.numVars × Bool, σ (vL F l) = (σ (mP F l.1) == l.2) := by
    rintro ⟨x, s⟩
    cases s <;> simp [vL, hN]
  refine ⟨fun x => σ (mP F x), fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
  have h1 := hσ _ (mem_cl3 F j
    (c := (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j)) (by simp [cl3]))
  have h2 := hσ _ (mem_cl3 F j (c := (vY' F j, vL F (F.clauses.get j).2.2, vZ F)) (by simp [cl3]))
  have h3 := hσ _ (mem_cl3 F j (c := (vY F j, vY' F j, vY' F j)) (by simp [cl3]))
  simp only [hL, hz] at h1 h2 h3
  show σ (mP F _) = _ ∨ σ (mP F _) = _ ∨ σ (mP F _) = _
  revert h1 h2 h3
  cases σ (mP F (F.clauses.get j).1.1) <;> cases (F.clauses.get j).1.2 <;>
    cases σ (mP F (F.clauses.get j).2.1.1) <;> cases (F.clauses.get j).2.1.2 <;>
    cases σ (mP F (F.clauses.get j).2.2.1) <;> cases (F.clauses.get j).2.2.2 <;>
    cases σ (vY F j) <;> cases σ (vY' F j) <;> simp

/-- The assignment of the monotone instance built from a 3-SAT assignment `τ` (by variable index). -/
def sigN (F : S3) (τ : Fin F.numVars → Bool) (v : ℕ) : Bool :=
  if h : v < F.numVars then τ ⟨v, h⟩
  else if h2 : v < 2 * F.numVars then !τ ⟨v - F.numVars, by omega⟩
  else if h3 : v < 2 * F.numVars + F.clauses.length then
    !((τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.2) ||
      (τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.2))
  else if h4 : v < 2 * F.numVars + 2 * F.clauses.length then
    ((τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.1 ==
        (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.2) ||
      (τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.1 ==
        (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.2))
  else false

def sig (F : S3) (τ : Fin F.numVars → Bool) (v : Fin (nv F)) : Bool := sigN F τ v.val

theorem toM_complete (F : S3) (h : F.Sat) : (toM F).Feasible := by
  obtain ⟨τ, hτ⟩ := h
  have sP : ∀ x, sig F τ (mP F x) = τ x := by
    intro x
    show sigN F τ x.val = _
    rw [sigN, dif_pos x.isLt]
  have sN : ∀ x, sig F τ (vN F x) = !τ x := by
    intro x
    have hx := x.isLt
    show sigN F τ (F.numVars + x.val) = _
    rw [sigN, dif_neg (by omega), dif_pos (by omega)]
    congr 2
    ext; simp
  have sL : ∀ l : Fin F.numVars × Bool, sig F τ (vL F l) = (τ l.1 == l.2) := by
    rintro ⟨x, b⟩
    cases b <;> simp [vL, sP, sN]
  have sY : ∀ j : Fin F.clauses.length, sig F τ (vY F j) =
      !((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
    intro j
    have hj := j.isLt
    show sigN F τ (2 * F.numVars + j.val) = _
    rw [sigN, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have : (⟨2 * F.numVars + j.val - 2 * F.numVars, by omega⟩ : Fin F.clauses.length) = j := by ext; simp
    rw [this]
  have sY' : ∀ j : Fin F.clauses.length, sig F τ (vY' F j) =
      ((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
    intro j
    have hj := j.isLt
    show sigN F τ (2 * F.numVars + F.clauses.length + j.val) = _
    rw [sigN, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have : (⟨2 * F.numVars + F.clauses.length + j.val - 2 * F.numVars - F.clauses.length, by omega⟩ :
        Fin F.clauses.length) = j := by ext; simp only; omega
    rw [this]
  have sZ : sig F τ (vZ F) = false := by
    show sigN F τ (2 * F.numVars + 2 * F.clauses.length) = _
    rw [sigN, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  refine ⟨sig F τ, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    show ¬ (sig F τ (mP F x) = sig F τ (vN F x) ∧ sig F τ (vN F x) = sig F τ (vN F x))
    rw [sP, sN]
    cases τ x <;> simp
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hc
    have hsat := hτ _ (List.get_mem F.clauses j)
    have hj' : c = (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j) ∨
        c = (vY' F j, vL F (F.clauses.get j).2.2, vZ F) ∨ c = (vY F j, vY' F j, vY' F j) := by
      unfold cl3 at hj
      rcases List.mem_cons.mp hj with h | hj
      · exact Or.inl h
      rcases List.mem_cons.mp hj with h | hj
      · exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr (List.mem_singleton.mp hj))
    rcases hj' with rfl | rfl | rfl
    · show ¬ (sig F τ (vL F _) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vY F j))
      rw [sL, sL, sY]
      cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
        cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;> simp
    · show ¬ (sig F τ (vY' F j) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vZ F))
      rw [sL, sY', sZ]
      revert hsat
      cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
        cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;>
        cases τ (F.clauses.get j).2.2.1 <;> cases (F.clauses.get j).2.2.2 <;> simp
    · show ¬ (sig F τ (vY F j) = sig F τ (vY' F j) ∧ sig F τ (vY' F j) = sig F τ (vY' F j))
      rw [sY, sY']
      cases (τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) <;>
        cases (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2) <;> simp

/-- **3-SAT reduces to monotone not-all-equal 3-SAT**: `toM F` is not-all-equal satisfiable iff
`F` is satisfiable. -/
theorem toM_iff (F : S3) : (toM F).Feasible ↔ F.Sat := ⟨toM_sound F, toM_complete F⟩

end Gadgets
