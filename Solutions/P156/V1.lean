/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.Glue

/-! # Step H1: the verifier

The verifier reads `S = encodePair (x, w)`. `vm S` (the number of leading ones) is `|x|`, and
`n = ⌊√|x|⌋`. It checks that `n² = |x|`, that `n` is even and at least 6, that the bits of `x` form a
symmetric loopless adjacency matrix in which every vertex has degree 3, and that the first `n²` bits of
the witness `w` form an `n × n` permutation matrix `P` (row `r` names the vertex at position `r`;
positions `0 … m-1` and `m … 2m-1`, `m = n/2`, are the two cycles). Finally, for all positions `r, s`
in the same half, the vertices at `r` and `s` are adjacent iff `r` and `s` are cyclically consecutive.
-/

namespace P156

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

end P156
