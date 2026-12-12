/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.Helpers

/-! # The verifier

The verifier reads `S = encodePair (x, w)`. `vm S` (the number of leading ones) is `|x|`, and
`n = ⌊√|x|⌋`. It checks that `n² = |x|`, that `n` is even and at least 6, that the bits of `x` form a
symmetric loopless adjacency matrix in which every vertex has degree 3, and that the first `n²` bits of
the witness `w` form an `n × n` permutation matrix `P` (row `r` names the vertex at position `r`;
positions `0 … m-1` and `m … 2m-1`, `m = n/2`, are the two cycles). Finally, for all positions `r, s`
in the same half, the vertices at `r` and `s` are adjacent iff `r` and `s` are cyclically consecutive.
-/

namespace Gadgets

/-- Number of leading ones. -/
def vm (S : List Bool) : ℕ :=
  ((List.range S.length).filter (fun i => (List.range (i + 1)).all (fun j => S.getD j false))).length

/-- Bit `p` of the instance. -/
def vX (S : List Bool) (p : ℕ) : Bool := S.getD (vm S + 1 + p) false
/-- Bit `q` of the witness. -/
def vW (S : List Bool) (q : ℕ) : Bool := S.getD (2 * vm S + 1 + q) false
/-- The candidate order. -/
def vn (S : List Bool) : ℕ := Nat.sqrt (vm S)
/-- Adjacency bit. -/
def vA (S : List Bool) (n i j : ℕ) : Bool := vX S (i * n + j)
/-- Permutation bit: position `r` holds vertex `u`. -/
def vP (S : List Bool) (n r u : ℕ) : Bool := vW S (r * n + u)

def deg (S : List Bool) (n i : ℕ) : ℕ := ((List.range n).filter (fun j => vA S n i j)).length
def rowc (S : List Bool) (n r : ℕ) : ℕ := ((List.range n).filter (fun u => vP S n r u)).length
def colc (S : List Bool) (n u : ℕ) : ℕ := ((List.range n).filter (fun r => vP S n r u)).length

/-- Cyclic consecutiveness modulo `m`. -/
def cyc (m i j : ℕ) : Bool := decide ((i + 1) % m = j) || decide ((j + 1) % m = i)

def symOK (S : List Bool) (n : ℕ) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => vA S n i j == vA S n j i))
def diagOK (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun i => !(vA S n i i))
def degOK (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun i => decide (deg S n i = 3))
def rowOK (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun r => decide (rowc S n r = 1))
def colOK (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun u => decide (colc S n u = 1))

/-- Entries `a = r n + u` and `b = s n + v` of the permutation matrix. -/
def pairOK (S : List Bool) (n a b : ℕ) : Bool :=
  !(vP S n (a / n) (a % n) && vP S n (b / n) (b % n) && decide (a / n / (n / 2) = b / n / (n / 2))) ||
    (vA S n (a % n) (b % n) == cyc (n / 2) (a / n % (n / 2)) (b / n % (n / 2)))

def cycOK (S : List Bool) (n : ℕ) : Bool :=
  (List.range (n * n)).all (fun a => (List.range (n * n)).all (fun b => pairOK S n a b))

/-- The verifier for cycle permutation graphs on `encodePair (x, w)`; its checks are listed in the
module docstring. -/
def vfy (S : List Bool) : Bool :=
  decide (vn S * vn S = vm S) && decide (vn S % 2 = 0) && decide (6 ≤ vn S) &&
    symOK S (vn S) && diagOK S (vn S) && degOK S (vn S) && rowOK S (vn S) && colOK S (vn S) &&
    cycOK S (vn S)

end Gadgets

/-! # The verifier runs in polynomial time -/

namespace Gadgets
open Computability Turing

section L
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}

theorem cvm (hS : ComputableInPolyTime ea id S) : ComputableInPolyTime ea unaryUnit (fun x => vm (S x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hin := (qadd (qsnd (ea := ea)) (qconst 1)).forall_lt (qgetD hS2 qsnd)
  exact ((qlen hS).count_lt hin).of_eq fun _ => rfl

theorem cvX (hS : ComputableInPolyTime ea id S) {p : α → ℕ} (hp : ComputableInPolyTime ea unaryUnit p) :
    ComputableInPolyTime ea encodeBool (fun x => vX (S x) (p x)) :=
  (qgetD hS (qadd (qadd (cvm hS) (qconst 1)) hp)).of_eq fun _ => rfl

theorem cvW (hS : ComputableInPolyTime ea id S) {q : α → ℕ} (hq : ComputableInPolyTime ea unaryUnit q) :
    ComputableInPolyTime ea encodeBool (fun x => vW (S x) (q x)) :=
  (qgetD hS (qadd (qadd (qmul (qconst 2) (cvm hS)) (qconst 1)) hq)).of_eq fun _ => rfl

theorem cvn (hS : ComputableInPolyTime ea id S) : ComputableInPolyTime ea unaryUnit (fun x => vn (S x)) :=
  ((cvm hS).comp computableInPolyTime_isqrt_unary).of_eq fun _ => rfl

theorem cvA (hS : ComputableInPolyTime ea id S) (hn : ComputableInPolyTime ea unaryUnit n) {i j : α → ℕ}
    (hi : ComputableInPolyTime ea unaryUnit i) (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x => vA (S x) (n x) (i x) (j x)) :=
  (cvX hS (qadd (qmul hi hn) hj)).of_eq fun _ => rfl

theorem cvP (hS : ComputableInPolyTime ea id S) (hn : ComputableInPolyTime ea unaryUnit n) {i j : α → ℕ}
    (hi : ComputableInPolyTime ea unaryUnit i) (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x => vP (S x) (n x) (i x) (j x)) :=
  (cvW hS (qadd (qmul hi hn) hj)).of_eq fun _ => rfl

theorem ccyc {m i j : α → ℕ} (hm : ComputableInPolyTime ea unaryUnit m)
    (hi : ComputableInPolyTime ea unaryUnit i) (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x => cyc (m x) (i x) (j x)) :=
  ((qeq (qmod (qadd hi (qconst 1)) hm) hj).or (qeq (qmod (qadd hj (qconst 1)) hm) hi)).of_eq fun _ => rfl

section Lift
variable (hS : ComputableInPolyTime ea id S) (hn : ComputableInPolyTime ea unaryUnit n)
include hS hn

theorem csym : ComputableInPolyTime ea encodeBool (fun x => symOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hn2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1) := qfst.comp hn1
  have hi2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hj2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  exact (hn.forall_lt (hn1.forall_lt ((cvA hS2 hn2 hi2 hj2).beq_bool (cvA hS2 hn2 hj2 hi2)))).of_eq
    fun _ => rfl

theorem cdiag : ComputableInPolyTime ea encodeBool (fun x => diagOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  exact (hn.forall_lt (cvA hS1 hn1 qsnd qsnd).not).of_eq fun _ => rfl

theorem cdeg : ComputableInPolyTime ea encodeBool (fun x => degOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hn2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1) := qfst.comp hn1
  have hi2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hj2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  have hd : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => deg (S p.1) (n p.1) p.2) :=
    (hn1.count_lt (cvA hS2 hn2 hi2 hj2)).of_eq fun _ => rfl
  exact (hn.forall_lt (qeq hd (qconst 3))).of_eq fun _ => rfl

theorem crow : ComputableInPolyTime ea encodeBool (fun x => rowOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hn2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1) := qfst.comp hn1
  have hi2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hj2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  have hd : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => rowc (S p.1) (n p.1) p.2) :=
    (hn1.count_lt (cvP hS2 hn2 hi2 hj2)).of_eq fun _ => rfl
  exact (hn.forall_lt (qeq hd (qconst 1))).of_eq fun _ => rfl

theorem ccol : ComputableInPolyTime ea encodeBool (fun x => colOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hn2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1) := qfst.comp hn1
  have hi2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hj2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  have hd : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => colc (S p.1) (n p.1) p.2) :=
    (hn1.count_lt (cvP hS2 hn2 hj2 hi2)).of_eq fun _ => rfl
  exact (hn.forall_lt (qeq hd (qconst 1))).of_eq fun _ => rfl

theorem ccycOK : ComputableInPolyTime ea encodeBool (fun x => cycOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hn2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1) := qfst.comp hn1
  have ha : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hb : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  have hm : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1 / 2) :=
    qdiv hn2 (qconst 2)
  have hP := (((cvP hS2 hn2 (qdiv ha hn2) (qmod ha hn2)).and (cvP hS2 hn2 (qdiv hb hn2) (qmod hb hn2))).and
    (qeq (qdiv (qdiv ha hn2) hm) (qdiv (qdiv hb hn2) hm))).not.or
    ((cvA hS2 hn2 (qmod ha hn2) (qmod hb hn2)).beq_bool
      (ccyc hm (qmod (qdiv ha hn2) hm) (qmod (qdiv hb hn2) hm)))
  exact ((qmul hn hn).forall_lt ((qmul hn1 hn1).forall_lt hP)).of_eq fun _ => rfl

end Lift
end L

/-- The verifier runs in polynomial time. -/
theorem cvfy : ComputableInPolyTime (id : List Bool → List Bool) encodeBool vfy := by
  have hS : ComputableInPolyTime (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    computableInPolyTime_id _
  have hn := cvn hS
  exact ((((((((((qeq (qmul hn hn) (cvm hS)).and (qeq (qmod hn (qconst 2)) (qconst 0))).and
    (qle (qconst 6) hn)).and (csym hS hn)).and (cdiag hS hn)).and (cdeg hS hn)).and (crow hS hn)).and
    (ccol hS hn)).and (ccycOK hS hn))).of_eq fun _ => rfl

end Gadgets
