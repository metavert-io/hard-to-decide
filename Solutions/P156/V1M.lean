/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import P156.V1

/-! # Step H1: the verifier runs in polynomial time -/

namespace P156
open Computability Turing

section L
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}

abbrev E1 (ea : α → List αΓ) := encodeProdList ea unaryUnit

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

end P156
