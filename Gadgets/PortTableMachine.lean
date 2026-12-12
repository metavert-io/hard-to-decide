/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): reductions and gadgets.
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import Gadgets.MonotoneNAEMachine

/-! # The wire table written as explicit functions of the 3-SAT instance (for the machine)

For `F` (3-SAT, `n` variables, `m` clauses), `Φ = toM (toS3 F)` has `2n + 2m + 1` variables and `n + 3m` clauses;
`k = 2n + 2m + 3`, `N = 2k + 18 (n + 3m)`. Port `P = 2a + c` is out-port `c` of vertex `a`. `bitW F P Q` says
whether the wire sends port `P` to port `Q`.
-/

namespace Gadgets
open Computability Turing

def kF (F : ThreeSATInstance) : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1 + 2
def NF (F : ThreeSATInstance) : ℕ := kF F + (kF F + (F.numVars + 3 * F.clauses.length) * 18)

/-- Vertex `a'` is a gadget entry (level 0). -/
def ENT (k a : ℕ) : Bool := decide (2 * k ≤ a) && decide ((a - 2 * k) % 18 < 3)
/-- The occurrence of the gadget vertex `a'` (clause `(a' - 2k) / 18`, rail `(a' - 2k) % 3`). -/
def occA (k a : ℕ) : ℕ := 3 * ((a - 2 * k) / 18) + (a - 2 * k) % 3

/-- No occurrence of variable `v` before occurrence `o`. -/
def noneBef (F : ThreeSATInstance) (v o : ℕ) : Bool := (List.range o).all (fun p => !decide (varN F p = v))
/-- No occurrence of variable `v` strictly between occurrences `o` and `s`. -/
def noneBtw (F : ThreeSATInstance) (v o s : ℕ) : Bool :=
  (List.range s).all (fun p => !(decide (o < p) && decide (varN F p = v)))

/-- Port of `u a`, out-port 0: the entry of the first occurrence of `a`, or `w a`. -/
def bU0 (F : ThreeSATInstance) (a Q : ℕ) : Bool :=
  (decide (Q % 2 = 1) && ENT (kF F) (Q / 2) && decide (varN F (occA (kF F) (Q / 2)) = a) &&
      noneBef F a (occA (kF F) (Q / 2))) ||
    (decide (Q % 2 = 0) && decide (Q / 2 = kF F + a) && noneBef F a (nO F))

/-- Exit of occurrence `o`: the entry of the next occurrence of its variable, or `w` of that variable. -/
def bX (F : ThreeSATInstance) (o Q : ℕ) : Bool :=
  (decide (Q % 2 = 1) && ENT (kF F) (Q / 2) && decide (o < occA (kF F) (Q / 2)) &&
      decide (varN F (occA (kF F) (Q / 2)) = varN F o) && noneBtw F (varN F o) o (occA (kF F) (Q / 2))) ||
    (decide (Q % 2 = 0) && decide (Q / 2 = kF F + varN F o) && noneBtw F (varN F o) o (nO F))

/-- Whether Bang-Jensen and Yeo's port table for `toM (toS3 F)` sends port `P` to port `Q`. -/
def bitW (F : ThreeSATInstance) (P Q : ℕ) : Bool :=
  if decide (P / 2 < kF F) then
    (if decide (P % 2 = 1) then decide (Q / 2 = kF F + P / 2) && decide (Q % 2 = 1)
     else bU0 F (P / 2) Q)
  else if decide (P / 2 < 2 * kF F) then
    (if decide (P % 2 = 0) then decide (Q / 2 = (P / 2 - kF F + 1) % kF F) && decide (Q % 2 = 0)
     else decide (Q / 2 = (P / 2 - kF F + kF F - 1) % kF F) && decide (Q % 2 = 1))
  else
    (if decide (P % 2 = 0) then
      decide (Q / 2 = 2 * kF F + 18 * ((P / 2 - 2 * kF F) / 18) + 3 * ((P / 2 - 2 * kF F) % 18 / 3) +
        ((P / 2 - 2 * kF F) % 3 + 1) % 3) && decide (Q % 2 = 0)
     else if decide ((P / 2 - 2 * kF F) % 18 / 3 < 5) then decide (Q / 2 = P / 2 + 3) && decide (Q % 2 = 1)
     else bX F (3 * ((P / 2 - 2 * kF F) / 18) + (P / 2 - 2 * kF F) % 3) Q)

/-- The machine's output: the `2N × 2N` permutation matrix. -/
def redW (F : ThreeSATInstance) : List Bool :=
  (List.range (2 * NF F * (2 * NF F))).map (fun i => bitW F (i / (2 * NF F)) (i % (2 * NF F)))

section M
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → ThreeSATInstance}
  (hF : ComputableInPolyTime ea encodeThreeSAT F)
include hF

theorem ckF : ComputableInPolyTime ea unaryUnit (fun x => kF (F x)) :=
  (qadd (qadd (qadd (qmul (qconst 2) (cnv hF)) (qmul (qconst 2) (cnm hF))) (qconst 1)) (qconst 2)).of_eq
    fun _ => rfl

theorem cNF : ComputableInPolyTime ea unaryUnit (fun x => NF (F x)) :=
  (qadd (ckF hF) (qadd (ckF hF) (qmul (qadd (cnv hF) (qmul (qconst 3) (cnm hF))) (qconst 18)))).of_eq
    fun _ => rfl

theorem cENT {a : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a) :
    ComputableInPolyTime ea encodeBool (fun x => ENT (kF (F x)) (a x)) :=
  ((qle (qmul (qconst 2) (ckF hF)) ha).and
    (qlt (qmod (qsub ha (qmul (qconst 2) (ckF hF))) (qconst 18)) (qconst 3))).of_eq fun _ => rfl

theorem coccA {a : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a) :
    ComputableInPolyTime ea unaryUnit (fun x => occA (kF (F x)) (a x)) :=
  (qadd (qmul (qconst 3) (qdiv (qsub ha (qmul (qconst 2) (ckF hF))) (qconst 18)))
    (qmod (qsub ha (qmul (qconst 2) (ckF hF))) (qconst 3))).of_eq fun _ => rfl

theorem cnoneBef {v o : α → ℕ} (hv : ComputableInPolyTime ea unaryUnit v)
    (ho : ComputableInPolyTime ea unaryUnit o) :
    ComputableInPolyTime ea encodeBool (fun x => noneBef (F x) (v x) (o x)) := by
  have hF1 : ComputableInPolyTime (E1 ea) encodeThreeSAT (fun p : α × ℕ => F p.1) := qfst.comp hF
  have hv1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => v p.1) := qfst.comp hv
  exact (ho.forall_lt (qeq (cvarN hF1 qsnd) hv1).not).of_eq fun _ => rfl

theorem cnoneBtw {v o s : α → ℕ} (hv : ComputableInPolyTime ea unaryUnit v)
    (ho : ComputableInPolyTime ea unaryUnit o) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool (fun x => noneBtw (F x) (v x) (o x) (s x)) := by
  have hF1 : ComputableInPolyTime (E1 ea) encodeThreeSAT (fun p : α × ℕ => F p.1) := qfst.comp hF
  have hv1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => v p.1) := qfst.comp hv
  have ho1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => o p.1) := qfst.comp ho
  exact (hs.forall_lt ((qlt ho1 qsnd).and (qeq (cvarN hF1 qsnd) hv1)).not).of_eq fun _ => rfl

theorem cbU0 {a Q : α → ℕ} (ha : ComputableInPolyTime ea unaryUnit a)
    (hQ : ComputableInPolyTime ea unaryUnit Q) :
    ComputableInPolyTime ea encodeBool (fun x => bU0 (F x) (a x) (Q x)) := by
  have hq2 := qdiv hQ (qconst 2)
  have hoc := coccA hF hq2
  exact (((((qeq (qmod hQ (qconst 2)) (qconst 1)).and (cENT hF hq2)).and (qeq (cvarN hF hoc) ha)).and
    (cnoneBef hF ha hoc)).or
    (((qeq (qmod hQ (qconst 2)) (qconst 0)).and (qeq hq2 (qadd (ckF hF) ha))).and
      (cnoneBef hF ha (cnO hF)))).of_eq fun _ => rfl

theorem cbX {o Q : α → ℕ} (ho : ComputableInPolyTime ea unaryUnit o)
    (hQ : ComputableInPolyTime ea unaryUnit Q) :
    ComputableInPolyTime ea encodeBool (fun x => bX (F x) (o x) (Q x)) := by
  have hq2 := qdiv hQ (qconst 2)
  have hoc := coccA hF hq2
  have hvo := cvarN hF ho
  exact ((((((qeq (qmod hQ (qconst 2)) (qconst 1)).and (cENT hF hq2)).and (qlt ho hoc)).and
    (qeq (cvarN hF hoc) hvo)).and (cnoneBtw hF hvo ho hoc)).or
    (((qeq (qmod hQ (qconst 2)) (qconst 0)).and (qeq hq2 (qadd (ckF hF) hvo))).and
      (cnoneBtw hF hvo ho (cnO hF)))).of_eq fun _ => rfl

theorem cbitW {P Q : α → ℕ} (hP : ComputableInPolyTime ea unaryUnit P)
    (hQ : ComputableInPolyTime ea unaryUnit Q) :
    ComputableInPolyTime ea encodeBool (fun x => bitW (F x) (P x) (Q x)) := by
  have hk := ckF hF
  have ha := qdiv hP (qconst 2)
  have hq2 := qdiv hQ (qconst 2)
  have hc := qmod hP (qconst 2)
  have hd := qmod hQ (qconst 2)
  have hg := qsub ha (qmul (qconst 2) hk)
  refine ((qlt ha hk).ite ((qeq hc (qconst 1)).ite ((qeq hq2 (qadd hk ha)).and (qeq hd (qconst 1)))
      (cbU0 hF ha hQ))
    ((qlt ha (qmul (qconst 2) hk)).ite
      ((qeq hc (qconst 0)).ite ((qeq hq2 (qmod (qadd (qsub ha hk) (qconst 1)) hk)).and (qeq hd (qconst 0)))
        ((qeq hq2 (qmod (qsub (qadd (qsub ha hk) hk) (qconst 1)) hk)).and (qeq hd (qconst 1))))
      ((qeq hc (qconst 0)).ite
        ((qeq hq2 (qadd (qadd (qadd (qmul (qconst 2) hk) (qmul (qconst 18) (qdiv hg (qconst 18))))
          (qmul (qconst 3) (qdiv (qmod hg (qconst 18)) (qconst 3))))
          (qmod (qadd (qmod hg (qconst 3)) (qconst 1)) (qconst 3)))).and (qeq hd (qconst 0)))
        ((qlt (qdiv (qmod hg (qconst 18)) (qconst 3)) (qconst 5)).ite
          ((qeq hq2 (qadd ha (qconst 3))).and (qeq hd (qconst 1)))
          (cbX hF (qadd (qmul (qconst 3) (qdiv hg (qconst 18))) (qmod hg (qconst 3))) hQ))))).of_eq ?_
  intro x
  rfl

end M

/-- `redW`, the port table's permutation matrix written from a 3-SAT instance, is computable in
polynomial time. -/
theorem credW : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) redW := by
  have hF : ComputableInPolyTime encodeThreeSAT encodeThreeSAT (fun F : ThreeSATInstance => F) :=
    computableInPolyTime_id _
  have hF1 : ComputableInPolyTime (E1 encodeThreeSAT) encodeThreeSAT (fun p : ThreeSATInstance × ℕ => p.1) :=
    qfst
  have hN1 := qmul (qconst 2) (cNF hF1)
  have hi : ComputableInPolyTime (E1 encodeThreeSAT) unaryUnit (fun p : ThreeSATInstance × ℕ => p.2) := qsnd
  exact ((qmul (qmul (qconst 2) (cNF hF)) (qmul (qconst 2) (cNF hF))).build_bool_list
    (cbitW hF1 (qdiv hi hN1) (qmod hi hN1))).of_eq fun _ => rfl

end Gadgets
