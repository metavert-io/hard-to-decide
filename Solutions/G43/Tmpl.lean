/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.PG

/-!
# The gadget graph for monotone not-all-equal 3-SAT

One block of 176 vertices per clause (local indices):
* `0..6`: the clause path `v1..v7`;
* `7 + 3r, 8 + 3r, 9 + 3r`: `A r`, `B r`, `B' r` for the occurrence of role `r` (`r < 3`);
* `16 + 8μ .. 23 + 8μ`: for each of the 20 marked edges `μ`, its subdivision vertex `U μ = 16 + 8μ`, then
  the buoy: `x = U μ + 1`, `a0 a1 a2 = U μ + 2..4`, `b0 b1 b2 = U μ + 5..7` (K33 with `a0 b0` subdivided by `x`).
Marked edges: `0 = v2v3`, `1 = v5v6`, and for role `r`, `2 + 6r + t` with `t = 0` spine `B r - A r`,
`t = 1` link `A r - B (succ)` (the only edge between blocks), `t = 2` pendant `A r - B' r`, `t = 3, 4, 5` the
leaf edges `B r - v`, `B' r - v`, `B' r - v` at the role's clause positions.
-/

namespace G43
open OMA.S_mo_43679

/-- Local copy of PaperLib's `MNAE3SATInstance` (same fields, same satisfaction). -/
structure Inst where
  numVars : ℕ
  clauses : List (Fin numVars × Fin numVars × Fin numVars)

/-- Not-all-equal satisfiability: some assignment gives no clause three equal values. -/
def Inst.Feasible (Φ : Inst) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)

/-! ## The template (one clause block), as functions on ℕ; `176` marks the dangling link port -/

def att : ℕ → ℕ → ℕ
  | 0, 0 => 0 | 0, 1 => 2 | 0, _ => 6
  | 1, 0 => 0 | 1, 1 => 4 | 1, _ => 6
  | _, 0 => 1 | _, 1 => 3 | _, _ => 5

/-- Local index of the subdivision vertex of marked edge `μ` (its buoy follows it). -/
def U (μ : ℕ) : ℕ := 16 + 8 * μ

def mp (μ : ℕ) : ℕ × ℕ :=
  if μ = 0 then (1, 2) else if μ = 1 then (4, 5) else
  match (μ - 2) % 6 with
  | 0 => (8 + 3 * ((μ - 2) / 6), 7 + 3 * ((μ - 2) / 6))
  | 1 => (7 + 3 * ((μ - 2) / 6), 176)
  | 2 => (7 + 3 * ((μ - 2) / 6), 9 + 3 * ((μ - 2) / 6))
  | 3 => (8 + 3 * ((μ - 2) / 6), att ((μ - 2) / 6) 0)
  | 4 => (9 + 3 * ((μ - 2) / 6), att ((μ - 2) / 6) 1)
  | _ => (9 + 3 * ((μ - 2) / 6), att ((μ - 2) / 6) 2)

def cv : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => U 5 | 0, _ => U 11
  | 1, 0 => 0 | 1, 1 => U 0 | 1, _ => U 17
  | 2, 0 => U 0 | 2, 1 => 3 | 2, _ => U 6
  | 3, 0 => 2 | 3, 1 => 4 | 3, _ => U 18
  | 4, 0 => 3 | 4, 1 => U 1 | 4, _ => U 12
  | 5, 0 => U 1 | 5, 1 => 6 | 5, _ => U 19
  | _, 0 => 5 | _, 1 => U 7 | _, _ => U 13

def tv : ℕ → ℕ → ℕ → ℕ
  | 0, r, 0 => U (2 + 6 * r) | 0, r, 1 => U (3 + 6 * r) | 0, r, _ => U (4 + 6 * r)
  | 1, r, 0 => U (2 + 6 * r) | 1, r, 1 => U (5 + 6 * r) | 1, _, _ => 176
  | _, r, 0 => U (4 + 6 * r) | _, r, 1 => U (6 + 6 * r) | _, r, _ => U (7 + 6 * r)

def bv : ℕ → ℕ → ℕ → ℕ
  | 0, μ, 0 => U μ + 1 | 0, μ, 1 => (mp μ).1 | 0, μ, _ => (mp μ).2
  | 1, μ, 0 => U μ | 1, μ, 1 => U μ + 2 | 1, μ, _ => U μ + 5
  | 2, μ, 0 => U μ + 1 | 2, μ, 1 => U μ + 6 | 2, μ, _ => U μ + 7
  | 3, μ, 0 => U μ + 5 | 3, μ, 1 => U μ + 6 | 3, μ, _ => U μ + 7
  | 4, μ, 0 => U μ + 5 | 4, μ, 1 => U μ + 6 | 4, μ, _ => U μ + 7
  | 5, μ, 0 => U μ + 1 | 5, μ, 1 => U μ + 3 | 5, μ, _ => U μ + 4
  | 6, μ, 0 => U μ + 2 | 6, μ, 1 => U μ + 3 | 6, μ, _ => U μ + 4
  | _, μ, 0 => U μ + 2 | _, μ, 1 => U μ + 3 | _, μ, _ => U μ + 4

/-- Local neighbour `k` of local vertex `i` (`176` = dangling). -/
def tn (i k : ℕ) : ℕ :=
  if i < 7 then cv i k
  else if i < 16 then tv ((i - 7) % 3) ((i - 7) / 3) k
  else bv ((i - 16) % 8) ((i - 16) / 8) k

/-- Local reverse port. -/
def lrp (i k : ℕ) : ℕ :=
  if tn (tn i k) 0 = i then 0 else if tn (tn i k) 1 = i then 1 else 2

/-- Vertices with a dangling port (always port 2): `B r` and the link subdivisions `U (3 + 6r)`. -/
def dng (i : ℕ) : Bool := (i == 8 || i == 11 || i == 14 || i == U 3 || i == U 9 || i == U 15)

/-- Finite check over all local half-edges. -/
def allH (p : ℕ → ℕ → Bool) : Bool := (List.range 176).all fun i => (List.range 3).all fun k => p i k

theorem allH_spec {p : ℕ → ℕ → Bool} (h : allH p = true) : ∀ i < 176, ∀ k < 3, p i k = true := by
  intro i hi k hk
  simp only [allH, List.all_eq_true, List.mem_range] at h
  exact h i hi k hk

def c3 (p : ℕ → Bool) : Bool := p 0 && p 1 && p 2

theorem c3_spec {p : ℕ → Bool} (h : c3 p = true) : ∀ k < 3, p k = true := by
  intro k hk
  simp only [c3, Bool.and_eq_true] at h
  interval_cases k <;> simp_all

def ck_range : Bool := allH fun i k => decide (tn i k ≤ 176)
def ck_dng : Bool := allH fun i k => (tn i k == 176) == (dng i && k == 2)
def ck_rp : Bool := allH fun i k => decide (176 ≤ tn i k) || (decide (lrp i k < 3) && tn (tn i k) (lrp i k) == i)
def ck_inj : Bool := allH fun i k => c3 fun j => tn i k != tn i j || k == j
def ck_irr : Bool := allH fun i k => tn i k != i
def ck_tf : Bool := allH fun i k => decide (176 ≤ tn i k) ||
  c3 (fun k1 => c3 fun k2 => tn (tn i k) k1 != tn i k2 || tn i k2 == 176)
def ck_dd : Bool := allH fun i k => decide (176 ≤ tn i k) || !(dng i && dng (tn i k))

theorem ck_range_ok : ck_range = true := by decide +kernel
theorem ck_dng_ok : ck_dng = true := by decide +kernel
theorem ck_rp_ok : ck_rp = true := by decide +kernel
/-- The template has no repeated neighbours (checked by the kernel). -/
theorem ck_inj_ok : ck_inj = true := by decide +kernel
theorem ck_irr_ok : ck_irr = true := by decide +kernel
/-- The template is triangle-free (checked by the kernel). -/
theorem ck_tf_ok : ck_tf = true := by decide +kernel
theorem ck_dd_ok : ck_dd = true := by decide +kernel

def isUL (t : ℕ) : Bool := t == 40 || t == 88 || t == 136
def isBv (t : ℕ) : Bool := t == 8 || t == 11 || t == 14
/-- `t` is not of the type of the far end of `i`'s dangling port. -/
def tgtOK (i t : ℕ) : Bool := if i < 16 then !isUL t else !isBv t

def ck_dshape : Bool := (List.range 176).all fun i => !dng i ||
  (if i < 16 then (i - 8) / 3 < 3 && i == 8 + 3 * ((i - 8) / 3)
   else (i - 40) / 48 < 3 && i == 40 + 48 * ((i - 40) / 48))
def ck_dt : Bool := (List.range 176).all fun i => !dng i || (tgtOK i (tn i 0) && tgtOK i (tn i 1))
def ck_tfa : Bool := allH fun i k => decide (176 ≤ tn i k) || !dng (tn i k) ||
  c3 (fun k2 => tn i k2 == 176 || tgtOK (tn i k) (tn i k2))
def ck_tfb : Bool := (List.range 176).all fun i => !dng i ||
  ((List.range 176).all fun X => !(if i < 16 then isUL X else isBv X) ||
    (c3 fun k1 => c3 fun k2 => k1 == 2 || k2 == 2 || tn X k1 != tn i k2))

theorem ck_dshape_ok : ck_dshape = true := by decide +kernel
theorem ck_dt_ok : ck_dt = true := by decide +kernel
theorem ck_tfa_ok : ck_tfa = true := by decide +kernel
theorem ck_tfb_ok : ck_tfb = true := by decide +kernel

end G43
