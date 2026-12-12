/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M4

/-!
# mo-314508, part 5: membership in NP

The verifier reads `S = encodePair (x, w)` directly. With `m = (|S| - 1) / 5` it checks that
`S` starts with `m` ones and a zero and has length `5m + 1` (so `m = |x|` and `|w| = 3|x|`), that
`m = n²` and the bits of `x` form a symmetric loopless adjacency matrix on `n` vertices, and that
`w` holds a length `L` in unary (its first `n` bits) followed by two `n × n` blocks of rows that
describe cyclic sequences of lengths `L` and `L + 1` (each row names one vertex, no vertex twice,
consecutive rows adjacent).
-/

namespace MO314508

open Computability Turing SimpleGraph

/-! ### Bits of `encodePair` -/

theorem getD_app_left {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem getD_app_right {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

section Pair
variable (x w : List Bool)

theorem pair_len : (OMA.S_mo_314508.encodePair (x, w)).length = 2 * x.length + 1 + w.length := by
  simp only [OMA.S_mo_314508.encodePair, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

theorem pair_one {i : ℕ} (h : i < x.length) : (OMA.S_mo_314508.encodePair (x, w)).getD i false = true := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [getD_app_left (by simp; omega), getD_app_left (by simp; omega), getD_app_left (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h]
  rfl

theorem pair_zero : (OMA.S_mo_314508.encodePair (x, w)).getD x.length false = false := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [getD_app_left (by simp), getD_app_left (by simp), getD_app_right (by simp)]
  simp

theorem pair_x {j : ℕ} (h : j < x.length) :
    (OMA.S_mo_314508.encodePair (x, w)).getD (x.length + 1 + j) false = x.getD j false := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [getD_app_left (by simp; omega), getD_app_right (by simp)]
  simp

theorem pair_w (t : ℕ) :
    (OMA.S_mo_314508.encodePair (x, w)).getD (2 * x.length + 1 + t) false = w.getD t false := by
  simp only [OMA.S_mo_314508.encodePair]
  rw [getD_app_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  congr 1
  omega

end Pair

/-! ### The verifier -/

def vm (S : List Bool) : ℕ := (S.length - 1) / 5
def vn (S : List Bool) : ℕ := Nat.sqrt (vm S)
def vX (S : List Bool) (a b : ℕ) : Bool := S.getD (vm S + 1 + a * vn S + b) false
def vW (S : List Bool) (t : ℕ) : Bool := S.getD (2 * vm S + 1 + t) false
def vL (S : List Bool) : ℕ := ((List.range (vn S)).filter (fun t => vW S t)).length
def vY (S : List Bool) (c r v : ℕ) : Bool := vW S (vn S + (c * vn S + r) * vn S + v)

/-- `S` has length `5m + 1` (`m = vm S`), starts with `m` ones and a zero, and `m = n²` (`n = vn S`). -/
def headOK (S : List Bool) : Bool :=
  decide (S.length = 5 * vm S + 1) && (List.range (vm S)).all (fun i => S.getD i false) &&
    !(S.getD (vm S) false) && decide (vn S * vn S = vm S)

/-- The `n × n` matrix of `x` is symmetric with a zero diagonal. -/
def graphOK (S : List Bool) : Bool :=
  (List.range (vn S)).all (fun a =>
    (List.range (vn S)).all (fun b => vX S a b == vX S b a) && !(vX S a a))

/-- The number `L` of ones among the first `n` bits of the witness satisfies `3 ≤ L` and `L + 1 ≤ n`. -/
def lenOK (S : List Bool) : Bool := decide (3 ≤ vL S) && decide (vL S + 1 ≤ vn S)

/-- Each of the first `L + c` rows of block `c` (rows of `n` bits) names some vertex. -/
def rowsOK (S : List Bool) (c : ℕ) : Bool :=
  (List.range (vL S + c)).all (fun r => (List.range (vn S)).any (fun v => vY S c r v))

/-- No vertex is named by two different rows among the first `L + c` rows of block `c`. -/
def injOK (S : List Bool) (c : ℕ) : Bool :=
  (List.range (vL S + c)).all (fun r => (List.range (vL S + c)).all (fun r' =>
    (List.range (vn S)).all (fun v => !(vY S c r v && vY S c r' v) || decide (r = r'))))

/-- Cyclically consecutive rows of block `c` name adjacent vertices. -/
def adjOK (S : List Bool) (c : ℕ) : Bool :=
  (List.range (vL S + c)).all (fun r => (List.range (vn S)).all (fun a =>
    (List.range (vn S)).all (fun b =>
      !(vY S c r a && vY S c ((r + 1) % (vL S + c)) b) || vX S a b)))

/-- The verifier for NEARLY-EQUAL-CYCLE-PAIR on `encodePair (x, w)`: the checks above, for the blocks of
`L` and `L + 1` rows. -/
def vfy (S : List Bool) : Bool :=
  headOK S && graphOK S && lenOK S && rowsOK S 0 && injOK S 0 && adjOK S 0 &&
    rowsOK S 1 && injOK S 1 && adjOK S 1

/-! ### Decoding cycles from the checks -/

theorem cyc_of_checks {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (G : SimpleGraph (Fin n)) (Y : ℕ → ℕ → Bool)
    (X : ℕ → ℕ → Bool) (hG : ∀ a b : Fin n, X a.1 b.1 = true → G.Adj a b)
    (hrows : ∀ r < ℓ, ∃ v < n, Y r v = true)
    (hinj : ∀ r < ℓ, ∀ r' < ℓ, ∀ v < n, Y r v = true → Y r' v = true → r = r')
    (hadj : ∀ r < ℓ, ∀ a < n, ∀ b < n, Y r a = true → Y ((r + 1) % ℓ) b = true → X a b = true) :
    cycleGraph ℓ ⊑ G := by
  haveI : NeZero ℓ := ⟨by omega⟩
  have hex : ∀ r : Fin ℓ, ∃ v : Fin n, Y r.1 v.1 = true := fun r => by
    obtain ⟨v, hv, h⟩ := hrows r.1 r.2
    exact ⟨⟨v, hv⟩, h⟩
  let f : Fin ℓ → Fin n := fun r => Classical.choose (hex r)
  have hf : ∀ r, Y r.1 (f r).1 = true := fun r => Classical.choose_spec (hex r)
  refine isContained_of_cyclic (by omega) f (fun r r' h => Fin.ext ?_) fun r => ?_
  · exact hinj r.1 r.2 r'.1 r'.2 (f r).1 (f r).2 (hf r) (by rw [h]; exact hf r')
  · apply hG
    have hval : (r + 1).1 = (r.1 + 1) % ℓ := by rw [Fin.val_add, fin_one_val (by omega)]
    have h2 := hf (r + 1)
    rw [hval] at h2
    exact hadj r.1 r.2 (f r).1 (f r).2 (f (r + 1)).1 (f (r + 1)).2 (hf r) h2

theorem count_lt_range (L n : ℕ) :
    ((List.range n).filter (fun t => decide (t < L))).length = min L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < L
    · simp [h]; omega
    · simp [h]; omega

end MO314508
