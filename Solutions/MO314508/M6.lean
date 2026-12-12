/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M5

/-!
# mo-314508, part 6: the verifier runs in polynomial time
-/

namespace MO314508

open Computability Turing

section Lift
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool}

theorem cvm (hS : ComputableInPolyTime ea id S) :
    ComputableInPolyTime ea unaryUnit (fun x => vm (S x)) :=
  pdiv (psub (hS.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 1))
    (pconst 5)

theorem cvn (hS : ComputableInPolyTime ea id S) :
    ComputableInPolyTime ea unaryUnit (fun x => vn (S x)) :=
  (cvm hS).comp computableInPolyTime_isqrt_unary

theorem cvX (hS : ComputableInPolyTime ea id S) {a b : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun x => vX (S x) (a x) (b x)) :=
  pgetD hS (padd (padd (padd (cvm hS) (pconst 1)) (pmul ha (cvn hS))) hb)

theorem cvW (hS : ComputableInPolyTime ea id S) {t : α → ℕ}
    (ht : ComputableInPolyTime ea unaryUnit t) :
    ComputableInPolyTime ea encodeBool (fun x => vW (S x) (t x)) :=
  pgetD hS (padd (padd (pmul (pconst 2) (cvm hS)) (pconst 1)) ht)

theorem cvL (hS : ComputableInPolyTime ea id S) :
    ComputableInPolyTime ea unaryUnit (fun x => vL (S x)) :=
  (cvn hS).count_lt (cvW (pfst.comp hS) psnd)

theorem cvY (hS : ComputableInPolyTime ea id S) {c r v : α → ℕ}
    (hc : ComputableInPolyTime ea unaryUnit c) (hr : ComputableInPolyTime ea unaryUnit r)
    (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool (fun x => vY (S x) (c x) (r x) (v x)) :=
  cvW hS (padd (padd (cvn hS) (pmul (padd (pmul hc (cvn hS)) hr) (cvn hS))) hv)

end Lift

theorem chead : ComputableInPolyTime (id : List Bool → List Bool) encodeBool headOK := by
  have hS : ComputableInPolyTime (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    computableInPolyTime_id _
  have hlen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit (fun S : List Bool => S.length) :=
    computableInPolyTime_length _
  have h1 := peq hlen (padd (pmul (pconst 5) (cvm hS)) (pconst 1))
  have h2 := (cvm hS).forall_lt (pgetD (pfst.comp hS) psnd)
  have h3 := (pgetD hS (cvm hS)).not
  have h4 := peq (pmul (cvn hS) (cvn hS)) (cvm hS)
  exact ((h1.and h2).and h3).and h4

theorem cgraph : ComputableInPolyTime (id : List Bool → List Bool) encodeBool graphOK := by
  have hS : ComputableInPolyTime (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    computableInPolyTime_id _
  have hS1 : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) id
      (fun q : List Bool × ℕ => q.1) := pfst
  have hS2 : ComputableInPolyTime (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
      unaryUnit) id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := pfst.comp hS1
  have ha2 : ComputableInPolyTime (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
      unaryUnit) unaryUnit (fun q : (List Bool × ℕ) × ℕ => q.1.2) := pfst.comp psnd
  have hb2 : ComputableInPolyTime (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
      unaryUnit) unaryUnit (fun q : (List Bool × ℕ) × ℕ => q.2) := psnd
  have hinner := (cvn hS1).forall_lt ((cvX hS2 ha2 hb2).beq_bool (cvX hS2 hb2 ha2))
  have hdiag := (cvX hS1 psnd psnd).not
  exact (cvn hS).forall_lt (hinner.and hdiag)

theorem clen : ComputableInPolyTime (id : List Bool → List Bool) encodeBool lenOK := by
  have hS : ComputableInPolyTime (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    computableInPolyTime_id _
  exact (ple (pconst 3) (cvL hS)).and (ple (padd (cvL hS) (pconst 1)) (cvn hS))

section Cyc

/-- Inputs `(S, c)`. -/
abbrev e0 := encodeProdList (id : List Bool → List Bool) unaryUnit
abbrev e1 := encodeProdList e0 unaryUnit
abbrev e2 := encodeProdList e1 unaryUnit
abbrev e3 := encodeProdList e2 unaryUnit

theorem crows : ComputableInPolyTime e0 encodeBool (fun q : List Bool × ℕ => rowsOK q.1 q.2) := by
  have hS : ComputableInPolyTime e0 id (fun q : List Bool × ℕ => q.1) := pfst
  have hc : ComputableInPolyTime e0 unaryUnit (fun q : List Bool × ℕ => q.2) := psnd
  have hS1 : ComputableInPolyTime e1 id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := pfst.comp hS
  have hc1 : ComputableInPolyTime e1 unaryUnit (fun q : (List Bool × ℕ) × ℕ => q.1.2) := pfst.comp hc
  have hS2 : ComputableInPolyTime e2 id (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) := pfst.comp hS1
  have hc2 : ComputableInPolyTime e2 unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) := pfst.comp hc1
  have hr2 : ComputableInPolyTime e2 unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.2) :=
    pfst.comp psnd
  have hv2 : ComputableInPolyTime e2 unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.2) := psnd
  exact (padd (cvL hS) hc).forall_lt ((cvn hS1).exists_lt (cvY hS2 hc2 hr2 hv2))

theorem cinj : ComputableInPolyTime e0 encodeBool (fun q : List Bool × ℕ => injOK q.1 q.2) := by
  have hS : ComputableInPolyTime e0 id (fun q : List Bool × ℕ => q.1) := pfst
  have hc : ComputableInPolyTime e0 unaryUnit (fun q : List Bool × ℕ => q.2) := psnd
  have hS1 : ComputableInPolyTime e1 id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := pfst.comp hS
  have hc1 : ComputableInPolyTime e1 unaryUnit (fun q : (List Bool × ℕ) × ℕ => q.1.2) := pfst.comp hc
  have hS2 : ComputableInPolyTime e2 id (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) := pfst.comp hS1
  have hc2 : ComputableInPolyTime e2 unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) := pfst.comp hc1
  have hS3 : ComputableInPolyTime e3 id (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) := pfst.comp hS2
  have hc3 : ComputableInPolyTime e3 unaryUnit (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) := pfst.comp hc2
  have hr3 : ComputableInPolyTime e3 unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hr'3 : ComputableInPolyTime e3 unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime e3 unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.2) := psnd
  have hbody := ((cvY hS3 hc3 hr3 hv3).and (cvY hS3 hc3 hr'3 hv3)).not.or (peq hr3 hr'3)
  exact (padd (cvL hS) hc).forall_lt ((padd (cvL hS1) hc1).forall_lt ((cvn hS2).forall_lt hbody))

theorem cadj : ComputableInPolyTime e0 encodeBool (fun q : List Bool × ℕ => adjOK q.1 q.2) := by
  have hS : ComputableInPolyTime e0 id (fun q : List Bool × ℕ => q.1) := pfst
  have hc : ComputableInPolyTime e0 unaryUnit (fun q : List Bool × ℕ => q.2) := psnd
  have hS1 : ComputableInPolyTime e1 id (fun q : (List Bool × ℕ) × ℕ => q.1.1) := pfst.comp hS
  have hc1 : ComputableInPolyTime e1 unaryUnit (fun q : (List Bool × ℕ) × ℕ => q.1.2) := pfst.comp hc
  have hS2 : ComputableInPolyTime e2 id (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) := pfst.comp hS1
  have hc2 : ComputableInPolyTime e2 unaryUnit (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) := pfst.comp hc1
  have hS3 : ComputableInPolyTime e3 id (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) := pfst.comp hS2
  have hc3 : ComputableInPolyTime e3 unaryUnit (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) := pfst.comp hc2
  have hr3 : ComputableInPolyTime e3 unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) := pfst.comp (pfst.comp psnd)
  have ha3 : ComputableInPolyTime e3 unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) := pfst.comp psnd
  have hb3 : ComputableInPolyTime e3 unaryUnit
      (fun q : (((List Bool × ℕ) × ℕ) × ℕ) × ℕ => q.2) := psnd
  have hnext := pmod (padd hr3 (pconst 1)) (padd (cvL hS3) hc3)
  have hbody := ((cvY hS3 hc3 hr3 ha3).and (cvY hS3 hc3 hnext hb3)).not.or (cvX hS3 ha3 hb3)
  exact (padd (cvL hS) hc).forall_lt ((cvn hS1).forall_lt ((cvn hS2).forall_lt hbody))

end Cyc

/-- The verifier runs in polynomial time. -/
theorem cvfy : ComputableInPolyTime (id : List Bool → List Bool) encodeBool vfy := by
  have hS : ComputableInPolyTime (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    computableInPolyTime_id _
  have at0 : ComputableInPolyTime (id : List Bool → List Bool) e0 (fun S : List Bool => (S, 0)) :=
    hS.prodMk (pconst 0)
  have at1 : ComputableInPolyTime (id : List Bool → List Bool) e0 (fun S : List Bool => (S, 1)) :=
    hS.prodMk (pconst 1)
  exact ((((((((chead.and cgraph).and clen).and (at0.comp crows)).and (at0.comp cinj)).and
    (at0.comp cadj)).and (at1.comp crows)).and (at1.comp cinj)).and (at1.comp cadj))

end MO314508
