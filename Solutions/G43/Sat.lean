/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Enc

/-! # 3-SAT to monotone not-all-equal 3-SAT (repeated variables in a clause are allowed by our gadget)

For a 3-CNF `F` with `n` variables and `m` clauses: variables `P x`, `N x` (`x < n`), `Y j`, `Y' j` (`j < m`), `Z`;
clauses `(P x, N x, N x)` (so `N x = ¬ P x`), `(Y j, Y' j, Y' j)` (so `Y' j = ¬ Y j`), and for the clause
`l1 ∨ l2 ∨ l3`: `(l1, l2, Y j)` and `(Y' j, l3, Z)`, where a literal `(x, true)` is `P x` and `(x, false)` is `N x`.
-/

namespace G43
open OMA.S_mo_43679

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

def vP (x : Fin F.numVars) : Fin (nv F) := ⟨x.val, by unfold nv; omega⟩
def vN (x : Fin F.numVars) : Fin (nv F) := ⟨F.numVars + x.val, by unfold nv; omega⟩
def vY (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + j.val, by unfold nv; omega⟩
def vY' (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + F.clauses.length + j.val, by unfold nv; omega⟩
def vZ : Fin (nv F) := ⟨2 * F.numVars + 2 * F.clauses.length, by unfold nv; omega⟩
def vL (l : Fin F.numVars × Bool) : Fin (nv F) := if l.2 then vP F l.1 else vN F l.1

/-- The three clauses produced for clause `j`. -/
def cl3 (j : Fin F.clauses.length) : List (Fin (nv F) × Fin (nv F) × Fin (nv F)) :=
  [(vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j),
   (vY' F j, vL F (F.clauses.get j).2.2, vZ F), (vY F j, vY' F j, vY' F j)]

/-- The monotone not-all-equal 3-SAT instance of a 3-CNF `F` (the clauses are listed above). -/
def toM : Inst where
  numVars := nv F
  clauses := (List.finRange F.numVars).map (fun x => (vP F x, vN F x, vN F x)) ++
    (List.finRange F.clauses.length).flatMap (cl3 F)

end

/-- Not-all-equal is invariant under negating everything. -/
theorem nae_not {a b c : Bool} : ¬ ((!a) = (!b) ∧ (!b) = (!c)) ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem mem_cl3 (F : S3) (j : Fin F.clauses.length) {c} (hc : c ∈ cl3 F j) : c ∈ (toM F).clauses :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩)

theorem mem_cons (F : S3) (x : Fin F.numVars) : (vP F x, vN F x, vN F x) ∈ (toM F).clauses :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)

theorem toM_sound (F : S3) (h : (toM F).Feasible) : F.Sat := by
  obtain ⟨σ0, hσ0⟩ := h
  -- normalise `Z` to `false`
  obtain ⟨σ, hσ, hz⟩ : ∃ σ : Fin (nv F) → Bool,
      (∀ c ∈ (toM F).clauses, ¬ (σ c.1 = σ c.2.1 ∧ σ c.2.1 = σ c.2.2)) ∧ σ (vZ F) = false := by
    by_cases hz : σ0 (vZ F) = false
    · exact ⟨σ0, hσ0, hz⟩
    · exact ⟨fun v => !σ0 v, fun c hc => nae_not.mpr (hσ0 c hc), by simpa using hz⟩
  have hN : ∀ x, σ (vN F x) = !σ (vP F x) := by
    intro x
    have := hσ _ (mem_cons F x)
    revert this; cases σ (vP F x) <;> cases σ (vN F x) <;> simp
  have hL : ∀ l : Fin F.numVars × Bool, σ (vL F l) = (σ (vP F l.1) == l.2) := by
    rintro ⟨x, s⟩
    cases s <;> simp [vL, hN]
  refine ⟨fun x => σ (vP F x), fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
  have h1 := hσ _ (mem_cl3 F j
    (c := (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j)) (by simp [cl3]))
  have h2 := hσ _ (mem_cl3 F j (c := (vY' F j, vL F (F.clauses.get j).2.2, vZ F)) (by simp [cl3]))
  have h3 := hσ _ (mem_cl3 F j (c := (vY F j, vY' F j, vY' F j)) (by simp [cl3]))
  simp only [hL, hz] at h1 h2 h3
  show σ (vP F _) = _ ∨ σ (vP F _) = _ ∨ σ (vP F _) = _
  revert h1 h2 h3
  cases σ (vP F (F.clauses.get j).1.1) <;> cases (F.clauses.get j).1.2 <;>
    cases σ (vP F (F.clauses.get j).2.1.1) <;> cases (F.clauses.get j).2.1.2 <;>
    cases σ (vP F (F.clauses.get j).2.2.1) <;> cases (F.clauses.get j).2.2.2 <;>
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
  have sP : ∀ x, sig F τ (vP F x) = τ x := by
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
    show ¬ (sig F τ (vP F x) = sig F τ (vN F x) ∧ sig F τ (vN F x) = sig F τ (vN F x))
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

/-- 3-SAT reduces to monotone not-all-equal 3-SAT: `toM F` is not-all-equal satisfiable iff `F` is
satisfiable. -/
theorem toM_iff (F : S3) : (toM F).Feasible ↔ F.Sat := ⟨toM_sound F, toM_complete F⟩

end G43

namespace G43
open OMA.S_mo_43679

/-- The composite pure map 3-SAT ↦ edge-triple instance is a correct reduction. -/
theorem sat_mem_yes (F : S3) :
    encode (nc (toM F) * 176) (gEdges (toM F)) (2 * (nc (toM F) * 176)) ∈ yesInstances ↔ F.Sat :=
  (mem_yes (toM F)).trans (toM_iff F)

end G43
