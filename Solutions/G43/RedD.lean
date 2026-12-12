/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.TB
import G43.Sat

/-! # The reduction's output as explicit functions of the 3-SAT instance (for the machine) -/

namespace G43
open OMA.S_mo_43679 Computability Turing

/-- PaperLib's 3-SAT instance as our `S3` (same fields). -/
def toS3 (F : ThreeSATInstance) : S3 := ⟨F.numVars, F.clauses⟩

/-- Vertex of a literal in the monotone instance: `P x = x`, `N x = n + x`. -/
def lv (F : ThreeSATInstance) (p : Bool) (v : ℕ) : ℕ := if p then v else F.numVars + v

/-- The variable of occurrence `o` (role `o % 3` of clause `o / 3`) of `toM (toS3 F)`. -/
def varN (F : ThreeSATInstance) (o : ℕ) : ℕ :=
  if decide (o / 3 < F.numVars) then
    (if decide (o % 3 = 0) then o / 3 else F.numVars + o / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 0) then
    (if decide (o % 3 = 0) then
      lv F (clauseLit1Pol F ((o / 3 - F.numVars) / 3)) (clauseLit1Var F ((o / 3 - F.numVars) / 3))
     else if decide (o % 3 = 1) then
      lv F (clauseLit2Pol F ((o / 3 - F.numVars) / 3)) (clauseLit2Var F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + (o / 3 - F.numVars) / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 1) then
    (if decide (o % 3 = 0) then 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3
     else if decide (o % 3 = 1) then
      lv F (clauseLit3Pol F ((o / 3 - F.numVars) / 3)) (clauseLit3Var F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + 2 * F.clauses.length)
  else
    (if decide (o % 3 = 0) then 2 * F.numVars + (o / 3 - F.numVars) / 3
     else 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3)

/-- Number of occurrences of `toM (toS3 F)`. -/
def nO (F : ThreeSATInstance) : ℕ := 3 * (F.numVars + 3 * F.clauses.length)

/-- `s` is the next occurrence of the same variable after `o`, cyclically. -/
def sucR (F : ThreeSATInstance) (o s : ℕ) : Bool :=
  decide (varN F s = varN F o) &&
  ((decide (o < s) && (List.range (nO F)).all (fun p =>
      !(decide (o < p) && decide (p < s) && decide (varN F p = varN F o)))) ||
   (decide (s ≤ o) && (List.range (nO F)).all (fun p =>
      !((decide (o < p) || decide (p < s)) && decide (varN F p = varN F o)))))

/-- Local adjacency table of the template through port `k`. -/
def tab (k : ℕ) : List Bool := (List.range (176 * 176)).map (fun q => decide (tn (q / 176) k = q % 176))

def ulq (i : ℕ) : Bool := decide (i = 40) || decide (i = 88) || decide (i = 136)
def bvq (i : ℕ) : Bool := decide (i = 8) || decide (i = 11) || decide (i = 14)

/-- Number of vertices of the output graph. -/
def NN (F : ThreeSATInstance) : ℕ := 176 * (F.numVars + 3 * F.clauses.length)

/-- The adjacency bit `(a, b)` of the output graph (upper triangle). -/
def entry (F : ThreeSATInstance) (a b : ℕ) : Bool :=
  decide (a < b) &&
  ((decide (a / 176 = b / 176) && ((tab 0).getD (176 * (a % 176) + b % 176) false ||
      (tab 1).getD (176 * (a % 176) + b % 176) false || (tab 2).getD (176 * (a % 176) + b % 176) false)) ||
   (ulq (a % 176) && bvq (b % 176) &&
      sucR F (3 * (a / 176) + (a % 176 - 40) / 48) (3 * (b / 176) + (b % 176 - 8) / 3)) ||
   (bvq (a % 176) && ulq (b % 176) &&
      sucR F (3 * (b / 176) + (b % 176 - 40) / 48) (3 * (a / 176) + (a % 176 - 8) / 3)))

/-- The reduction's output, written for the machine. -/
def redB (F : ThreeSATInstance) : List Bool :=
  frame (NN F).bits ++ (List.range (NN F * NN F)).map (fun k => entry F (k / NN F) (k % NN F)) ++
    (2 * NN F).bits

end G43
