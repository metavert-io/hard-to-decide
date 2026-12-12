/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.TB

/-! # The verifier for membership in NP

The verifier reads `S = frame x ++ w`. `vm S` (the number of leading ones) is `|x|`. For each candidate
`n ≤ |x|` it checks that `x` starts with `frame n.bits`, that the next `n²` bits form the upper triangle of a
cubic graph, that the rest of `x` is the binary expansion of some `t`, and that the witness `w` labels the
edges (label of matrix position `k` = number of ones in block `k` of width `n²`) so that every label class
has 0 or 3 edges and the classes' incident vertex counts sum to less than `t + 1`.
-/

namespace G43

/-- Number of leading ones. -/
def vm (S : List Bool) : ℕ :=
  ((List.range S.length).filter (fun i => (List.range (i + 1)).all (fun j => S.getD j false))).length

/-- Bit `p` of the instance. -/
def vX (S : List Bool) (p : ℕ) : Bool := S.getD (vm S + 1 + p) false
/-- Bit `q` of the witness. -/
def vW (S : List Bool) (q : ℕ) : Bool := S.getD (2 * vm S + 1 + q) false

def va (n : ℕ) : ℕ := n.bits.length
/-- Offset of the matrix inside the instance. -/
def vo (n : ℕ) : ℕ := 2 * va n + 1
/-- Offset of the threshold inside the instance. -/
def vT (n : ℕ) : ℕ := vo n + n * n
def vM (S : List Bool) (n i j : ℕ) : Bool := vX S (vo n + i * n + j)

def hdrOK (S : List Bool) (n : ℕ) : Bool :=
  (List.range (va n)).all (fun i => vX S i) && !(vX S (va n)) &&
  (List.range (va n)).all (fun i => vX S (va n + 1 + i) == n.bits.getD i false) && decide (vT n ≤ vm S)

def tailOK (S : List Bool) (n : ℕ) : Bool := decide (vm S = vT n) || vX S (vm S - 1)

def degc (S : List Bool) (n v : ℕ) : ℕ :=
  ((List.range (n * n)).filter (fun k => vM S n (k / n) (k % n) && (decide (k / n = v) || decide (k % n = v)))).length

def cubOK (S : List Bool) (n : ℕ) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => !(vM S n i j) || decide (i < j))) &&
  (List.range n).all (fun v => decide (degc S n v = 3))

/-- Label of matrix position `k`. -/
def vlab (S : List Bool) (n k : ℕ) : ℕ :=
  ((List.range (n * n)).filter (fun b => vW S (k * (n * n) + b))).length

def fibc (S : List Bool) (n l : ℕ) : ℕ :=
  ((List.range (n * n)).filter (fun k => vM S n (k / n) (k % n) && decide (vlab S n k = l))).length

def fibOK (S : List Bool) (n : ℕ) : Bool :=
  (List.range (n * n + 1)).all (fun l => decide (fibc S n l = 0) || decide (fibc S n l = 3))

/-- Vertex `v` is incident to an edge labelled `l`. -/
def incP (S : List Bool) (n l v : ℕ) : Bool :=
  (List.range (n * n)).any (fun k => vM S n (k / n) (k % n) && decide (vlab S n k = l) &&
    (decide (k / n = v) || decide (k % n = v)))

def vsum (S : List Bool) (n : ℕ) : ℕ :=
  ((List.range ((n * n + 1) * n)).filter (fun q => incP S n (q / n) (q % n))).length

def vrest (S : List Bool) (n : ℕ) : List Bool := (List.range (vm S - vT n)).map (fun i => vX S (vT n + i))

def thrOK (S : List Bool) (n : ℕ) : Bool := !((List.range (vsum S n)).any (fun t => leq t.bits (vrest S n)))

/-- All checks for one candidate number of vertices `n`. -/
def chk (S : List Bool) (n : ℕ) : Bool := hdrOK S n && tailOK S n && cubOK S n && fibOK S n && thrOK S n

/-- The verifier on `frame x ++ w`: some `n ≤ |x|` passes `chk` (see the module docstring). -/
def vfy (S : List Bool) : Bool := (List.range (vm S + 1)).any (fun n => chk S n)

end G43
