/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import Mathlib

/-! Monotone not-all-equal 3-SAT instances and the cyclic order of occurrences.
Copied from the mo-43679 development (`G43.Tmpl`, `G43.Ring`); namespace renamed. -/

namespace P156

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

end P156
