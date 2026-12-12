/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Vfy

/-! # The verifier runs in polynomial time -/

namespace G43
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

theorem cva (hn : ComputableInPolyTime ea unaryUnit n) : ComputableInPolyTime ea unaryUnit (fun x => va (n x)) :=
  (qlen (qbits hn)).of_eq fun _ => rfl

theorem cvo (hn : ComputableInPolyTime ea unaryUnit n) : ComputableInPolyTime ea unaryUnit (fun x => vo (n x)) :=
  (qadd (qmul (qconst 2) (cva hn)) (qconst 1)).of_eq fun _ => rfl

theorem cvT (hn : ComputableInPolyTime ea unaryUnit n) : ComputableInPolyTime ea unaryUnit (fun x => vT (n x)) :=
  (qadd (cvo hn) (qmul hn hn)).of_eq fun _ => rfl

theorem cvM (hS : ComputableInPolyTime ea id S) (hn : ComputableInPolyTime ea unaryUnit n) {i j : α → ℕ}
    (hi : ComputableInPolyTime ea unaryUnit i) (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x => vM (S x) (n x) (i x) (j x)) :=
  (cvX hS (qadd (qadd (cvo hn) (qmul hi hn)) hj)).of_eq fun _ => rfl

section Lift
variable (hS : ComputableInPolyTime ea id S) (hn : ComputableInPolyTime ea unaryUnit n)
include hS hn

theorem chdr : ComputableInPolyTime ea encodeBool (fun x => hdrOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have h1 := (cva hn).forall_lt (cvX hS1 qsnd)
  have h2 := (cvX hS (cva hn)).not
  have h3 := (cva hn).forall_lt ((cvX hS1 (qadd (qadd (cva hn1) (qconst 1)) qsnd)).beq_bool
    (qgetD (qbits hn1) qsnd))
  have h4 := qle (cvT hn) (cvm hS)
  exact (((h1.and h2).and h3).and h4).of_eq fun _ => rfl

theorem ctail : ComputableInPolyTime ea encodeBool (fun x => tailOK (S x) (n x)) :=
  ((qeq (cvm hS) (cvT hn)).or (cvX hS (qsub (cvm hS) (qconst 1)))).of_eq fun _ => rfl

theorem cdegc {v : α → ℕ} (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea unaryUnit (fun x => degc (S x) (n x) (v x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hv1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => v p.1) := qfst.comp hv
  have hk : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => p.2) := qsnd
  have hP := (cvM hS1 hn1 (qdiv hk hn1) (qmod hk hn1)).and ((qeq (qdiv hk hn1) hv1).or (qeq (qmod hk hn1) hv1))
  exact ((qmul hn hn).count_lt hP).of_eq fun _ => rfl

theorem ccub : ComputableInPolyTime ea encodeBool (fun x => cubOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hS2 : ComputableInPolyTime (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := qfst.comp hS1
  have hn2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => n p.1.1) := qfst.comp hn1
  have hi2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.1.2) := qfst.comp qsnd
  have hj2 : ComputableInPolyTime (E1 (E1 ea)) unaryUnit (fun p : (α × ℕ) × ℕ => p.2) := qsnd
  have inner := hn1.forall_lt ((cvM hS2 hn2 hi2 hj2).not.or (qlt hi2 hj2))
  have h1 := hn.forall_lt inner
  have h2 := hn.forall_lt (qeq (cdegc hS1 hn1 qsnd) (qconst 3))
  exact (h1.and h2).of_eq fun _ => rfl

theorem cvlab {k : α → ℕ} (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea unaryUnit (fun x => vlab (S x) (n x) (k x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hk1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => k p.1) := qfst.comp hk
  exact ((qmul hn hn).count_lt (cvW hS1 (qadd (qmul hk1 (qmul hn1 hn1)) qsnd))).of_eq fun _ => rfl

theorem cfibc {l : α → ℕ} (hl : ComputableInPolyTime ea unaryUnit l) :
    ComputableInPolyTime ea unaryUnit (fun x => fibc (S x) (n x) (l x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hl1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => l p.1) := qfst.comp hl
  have hk : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => p.2) := qsnd
  have hP := (cvM hS1 hn1 (qdiv hk hn1) (qmod hk hn1)).and (qeq (cvlab hS1 hn1 hk) hl1)
  exact ((qmul hn hn).count_lt hP).of_eq fun _ => rfl

theorem cfib : ComputableInPolyTime ea encodeBool (fun x => fibOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  exact ((qadd (qmul hn hn) (qconst 1)).forall_lt ((qeq (cfibc hS1 hn1 qsnd) (qconst 0)).or
    (qeq (cfibc hS1 hn1 qsnd) (qconst 3)))).of_eq fun _ => rfl

theorem cincP {l v : α → ℕ} (hl : ComputableInPolyTime ea unaryUnit l) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool (fun x => incP (S x) (n x) (l x) (v x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hl1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => l p.1) := qfst.comp hl
  have hv1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => v p.1) := qfst.comp hv
  have hk : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => p.2) := qsnd
  have hP := ((cvM hS1 hn1 (qdiv hk hn1) (qmod hk hn1)).and (qeq (cvlab hS1 hn1 hk) hl1)).and
    ((qeq (qdiv hk hn1) hv1).or (qeq (qmod hk hn1) hv1))
  exact ((qmul hn hn).exists_lt hP).of_eq fun _ => rfl

theorem cvsum : ComputableInPolyTime ea unaryUnit (fun x => vsum (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  have hq : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => p.2) := qsnd
  exact ((qmul (qadd (qmul hn hn) (qconst 1)) hn).count_lt
    (cincP hS1 hn1 (qdiv hq hn1) (qmod hq hn1))).of_eq fun _ => rfl

theorem cvrest : ComputableInPolyTime ea id (fun x => vrest (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  exact ((qsub (cvm hS) (cvT hn)).build_bool_list (cvX hS1 (qadd (cvT hn1) qsnd))).of_eq fun _ => rfl

theorem cthr : ComputableInPolyTime ea encodeBool (fun x => thrOK (S x) (n x)) := by
  have hS1 : ComputableInPolyTime (E1 ea) id (fun p : α × ℕ => S p.1) := qfst.comp hS
  have hn1 : ComputableInPolyTime (E1 ea) unaryUnit (fun p : α × ℕ => n p.1) := qfst.comp hn
  exact ((cvsum hS hn).exists_lt (qleq (qbits qsnd) (cvrest hS1 hn1))).not.of_eq fun _ => rfl

theorem cchk : ComputableInPolyTime ea encodeBool (fun x => chk (S x) (n x)) :=
  ((((chdr hS hn).and (ctail hS hn)).and (ccub hS hn)).and (cfib hS hn)).and (cthr hS hn) |>.of_eq fun _ => rfl

end Lift
end L

/-- The verifier runs in polynomial time. -/
theorem cvfy : ComputableInPolyTime (id : List Bool → List Bool) encodeBool vfy := by
  have hS : ComputableInPolyTime (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    computableInPolyTime_id _
  have hS1 : ComputableInPolyTime (E1 (id : List Bool → List Bool)) id (fun p : List Bool × ℕ => p.1) := qfst
  exact ((qadd (cvm hS) (qconst 1)).exists_lt (cchk hS1 qsnd)).of_eq fun _ => rfl

end G43
