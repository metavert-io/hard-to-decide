/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.Helpers

/-! # The expansion machine

For a bit string `x`, let `N = ⌊√|x|⌋` and read `x` as an `N × N` matrix `M` (row-major). The input is
valid when `N² = |x|`, `N` is even and at least 6, `M` is a permutation matrix, and no row `p` has its
one in a column `q` with `p / 2 = q / 2` (ports `2i` and `2i+1` belong to vertex `i`; a one in row `p`,
column `q` is the arc from out-port `p` to in-port `q`). On a valid input the machine writes the
`2N × 2N` adjacency matrix of the square expansion: vertex `I` lies in layer `I / N` (0: out-ports,
1: in-ports) at port `I % N`; two vertices are adjacent when they lie in different layers and either
belong to the same original vertex or are joined by the wire. Invalid inputs give the empty word.
-/

namespace Gadgets
open Computability Turing

def xN (x : List Bool) : ℕ := Nat.sqrt x.length
def xM (x : List Bool) (p q : ℕ) : Bool := x.getD (p * xN x + q) false
def xrowc (x : List Bool) (p : ℕ) : ℕ := ((List.range (xN x)).filter (fun q => xM x p q)).length
def xcolc (x : List Bool) (q : ℕ) : ℕ := ((List.range (xN x)).filter (fun p => xM x p q)).length

/-- `x` is a valid port table: `N = ⌊√|x|⌋` with `N² = |x|`, `N` even and at least 6, a permutation
matrix, and no loop. -/
def xvalid (x : List Bool) : Bool :=
  decide (xN x * xN x = x.length) && decide (xN x % 2 = 0) && decide (6 ≤ xN x) &&
    (List.range (xN x)).all (fun p => decide (xrowc x p = 1)) &&
    (List.range (xN x)).all (fun q => decide (xcolc x q = 1)) &&
    (List.range (xN x)).all (fun p => (List.range (xN x)).all (fun q => !(xM x p q) || !(decide (p / 2 = q / 2))))

/-- Entry `(I, J)` of the adjacency matrix of the square expansion. -/
def xbit (x : List Bool) (I J : ℕ) : Bool :=
  !(decide (I / xN x = J / xN x)) &&
    (decide (I % xN x / 2 = J % xN x / 2) ||
      (decide (I / xN x = 1) && xM x (J % xN x) (I % xN x)) ||
      (!(decide (I / xN x = 1)) && xM x (I % xN x) (J % xN x)))

/-- The machine's output: the `2N × 2N` adjacency matrix of the square expansion if `x` is a valid port
table, and the empty string otherwise. -/
def xexp (x : List Bool) : List Bool :=
  if xvalid x then
    (List.range (2 * xN x * (2 * xN x))).map (fun k => xbit x (k / (2 * xN x)) (k % (2 * xN x)))
  else []

section L
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {X : α → List Bool}

theorem cxN (hX : ComputableInPolyTime ea id X) : ComputableInPolyTime ea unaryUnit (fun a => xN (X a)) :=
  ((qlen hX).comp computableInPolyTime_isqrt_unary).of_eq fun _ => rfl

theorem cxM (hX : ComputableInPolyTime ea id X) {p q : α → ℕ} (hp : ComputableInPolyTime ea unaryUnit p)
    (hq : ComputableInPolyTime ea unaryUnit q) :
    ComputableInPolyTime ea encodeBool (fun a => xM (X a) (p a) (q a)) :=
  (qgetD hX (qadd (qmul hp (cxN hX)) hq)).of_eq fun _ => rfl

theorem cxvalid (hX : ComputableInPolyTime ea id X) :
    ComputableInPolyTime ea encodeBool (fun a => xvalid (X a)) := by
  have hX1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => X p.1) := qfst.comp hX
  have hX2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => X p.1.1) := qfst.comp hX1
  have hi2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hj2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  have hN := cxN hX
  have hN1 := cxN hX1
  have hrow : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => xrowc (X p.1) p.2) :=
    (hN1.count_lt (cxM hX2 hi2 hj2)).of_eq fun _ => rfl
  have hcol : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => xcolc (X p.1) p.2) :=
    (hN1.count_lt (cxM hX2 hj2 hi2)).of_eq fun _ => rfl
  have hloop := hN.forall_lt (hN1.forall_lt ((cxM hX2 hi2 hj2).not.or
    (qeq (qdiv hi2 (qconst 2)) (qdiv hj2 (qconst 2))).not))
  exact ((((((qeq (qmul hN hN) (qlen hX)).and (qeq (qmod hN (qconst 2)) (qconst 0))).and
    (qle (qconst 6) hN)).and (hN.forall_lt (qeq hrow (qconst 1)))).and
    (hN.forall_lt (qeq hcol (qconst 1)))).and hloop).of_eq fun _ => rfl

theorem cxbit (hX : ComputableInPolyTime ea id X) {I J : α → ℕ} (hI : ComputableInPolyTime ea unaryUnit I)
    (hJ : ComputableInPolyTime ea unaryUnit J) :
    ComputableInPolyTime ea encodeBool (fun a => xbit (X a) (I a) (J a)) := by
  have hN := cxN hX
  have hA : ComputableInPolyTime ea encodeBool (fun a => decide (I a / xN (X a) = 1)) := qeq (qdiv hI hN) (qconst 1)
  exact ((qeq (qdiv hI hN) (qdiv hJ hN)).not.and
    (((qeq (qdiv (qmod hI hN) (qconst 2)) (qdiv (qmod hJ hN) (qconst 2))).or
      (hA.and (cxM hX (qmod hJ hN) (qmod hI hN)))).or
      (hA.not.and (cxM hX (qmod hI hN) (qmod hJ hN))))).of_eq fun _ => rfl

end L

/-- The expansion machine runs in polynomial time. -/
theorem cxexp : ComputableInPolyTime (id : List Bool → List Bool) id xexp := by
  have hX : ComputableInPolyTime (id : List Bool → List Bool) id (fun x : List Bool => x) :=
    computableInPolyTime_id _
  have hX1 : ComputableInPolyTime (E1 (id : List Bool → List Bool)) id (fun p : List Bool × ℕ => p.1) := qfst
  have hN1 := cxN hX1
  have hk : ComputableInPolyTime (E1 (id : List Bool → List Bool)) unaryUnit (fun p : List Bool × ℕ => p.2) := qsnd
  have h2N1 := qmul (qconst 2) hN1
  have hb := (qmul (qmul (qconst 2) (cxN hX)) (qmul (qconst 2) (cxN hX))).build_bool_list
    (cxbit hX1 (qdiv hk h2N1) (qmod hk h2N1))
  exact ((cxvalid hX).ite hb (qconst [])).of_eq fun _ => rfl

end Gadgets
