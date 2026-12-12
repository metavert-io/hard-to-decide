/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.RedD

/-! # The reduction's output is computable in polynomial time -/

namespace G43
open OMA.S_mo_43679 Computability Turing

section M
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → ThreeSATInstance}

theorem cnv (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => (F x).numVars) :=
  hF.comp computableInPolyTime_numVars_threeSAT

theorem cnm (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => (F x).clauses.length) :=
  hF.comp computableInPolyTime_numClauses_threeSAT

theorem clv {p : α → Bool} {v : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (hp : ComputableInPolyTime ea encodeBool p) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea unaryUnit (fun x => lv (F x) (p x) (v x)) :=
  (ComputableInPolyTime.ite hp hv (qadd (cnv hF) hv)).of_eq fun _ => rfl

section Lits
variable {j : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F) (hj : ComputableInPolyTime ea unaryUnit j)
include hF hj

theorem c1v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit1Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit1Var
theorem c2v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit2Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit2Var
theorem c3v : ComputableInPolyTime ea unaryUnit (fun x => clauseLit3Var (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit3Var
theorem c1p : ComputableInPolyTime ea encodeBool (fun x => clauseLit1Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit1Pol
theorem c2p : ComputableInPolyTime ea encodeBool (fun x => clauseLit2Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit2Pol
theorem c3p : ComputableInPolyTime ea encodeBool (fun x => clauseLit3Pol (F x) (j x)) :=
  (hF.prodMk hj).comp computableInPolyTime_clauseLit3Pol

end Lits

/-- `varN` is computable in polynomial time from the encoded instance. -/
theorem cvarN {o : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (ho : ComputableInPolyTime ea unaryUnit o) :
    ComputableInPolyTime ea unaryUnit (fun x => varN (F x) (o x)) := by
  have hn := cnv hF
  have hm := cnm hF
  have hc := qdiv ho (qconst 3)
  have hr := qmod ho (qconst 3)
  have hd := qsub hc hn
  have hj := qdiv hd (qconst 3)
  have hs := qmod hd (qconst 3)
  have h2n := qmul (qconst 2) hn
  exact (ComputableInPolyTime.ite (qlt hc hn) (ComputableInPolyTime.ite (qeq hr (qconst 0)) hc (qadd hn hc))
    (ComputableInPolyTime.ite (qeq hs (qconst 0))
      (ComputableInPolyTime.ite (qeq hr (qconst 0)) (clv hF (c1p hF hj) (c1v hF hj))
        (ComputableInPolyTime.ite (qeq hr (qconst 1)) (clv hF (c2p hF hj) (c2v hF hj)) (qadd h2n hj)))
      (ComputableInPolyTime.ite (qeq hs (qconst 1))
        (ComputableInPolyTime.ite (qeq hr (qconst 0)) (qadd (qadd h2n hm) hj)
          (ComputableInPolyTime.ite (qeq hr (qconst 1)) (clv hF (c3p hF hj) (c3v hF hj))
            (qadd h2n (qmul (qconst 2) hm))))
        (ComputableInPolyTime.ite (qeq hr (qconst 0)) (qadd h2n hj) (qadd (qadd h2n hm) hj))))).of_eq
    fun _ => rfl

/-- `nO` is computable in polynomial time from the encoded instance. -/
theorem cnO (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => nO (F x)) :=
  qmul (qconst 3) (qadd (cnv hF) (qmul (qconst 3) (cnm hF)))

/-- `sucR` is computable in polynomial time from the encoded instance. -/
theorem csucR {o s : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (ho : ComputableInPolyTime ea unaryUnit o) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool (fun x => sucR (F x) (o x) (s x)) := by
  have hF1 : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeThreeSAT (fun q : α × ℕ => F q.1) :=
    qfst.comp hF
  have ho1 : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q : α × ℕ => o q.1) :=
    qfst.comp ho
  have hs1 : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q : α × ℕ => s q.1) :=
    qfst.comp hs
  have hp : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun q : α × ℕ => q.2) := qsnd
  have hvo1 := cvarN hF1 ho1
  have hvp := cvarN hF1 hp
  have b1 := (((qlt ho1 hp).and (qlt hp hs1)).and (qeq hvp hvo1)).not
  have b2 := (((qlt ho1 hp).or (qlt hp hs1)).and (qeq hvp hvo1)).not
  exact ((qeq (cvarN hF hs) (cvarN hF ho)).and (((qlt ho hs).and ((cnO hF).forall_lt b1)).or
    ((qle hs ho).and ((cnO hF).forall_lt b2)))).of_eq fun _ => rfl

theorem cul {i : α → ℕ} (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x => ulq (i x)) :=
  (((qeq hi (qconst 40)).or (qeq hi (qconst 88))).or (qeq hi (qconst 136))).of_eq fun _ => rfl

theorem cbv {i : α → ℕ} (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x => bvq (i x)) :=
  (((qeq hi (qconst 8)).or (qeq hi (qconst 11))).or (qeq hi (qconst 14))).of_eq fun _ => rfl

theorem centry {a b : α → ℕ} (hF : ComputableInPolyTime ea encodeThreeSAT F)
    (ha : ComputableInPolyTime ea unaryUnit a) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun x => entry (F x) (a x) (b x)) := by
  have hia := qmod ha (qconst 176)
  have hib := qmod hb (qconst 176)
  have hja := qdiv ha (qconst 176)
  have hjb := qdiv hb (qconst 176)
  have hidx := qadd (qmul (qconst 176) hia) hib
  have hloc := (qeq hja hjb).and (((qgetD (qconst (tab 0)) hidx).or (qgetD (qconst (tab 1)) hidx)).or
    (qgetD (qconst (tab 2)) hidx))
  have hc1 := ((cul hia).and (cbv hib)).and (csucR hF
    (qadd (qmul (qconst 3) hja) (qdiv (qsub hia (qconst 40)) (qconst 48)))
    (qadd (qmul (qconst 3) hjb) (qdiv (qsub hib (qconst 8)) (qconst 3))))
  have hc2 := ((cbv hia).and (cul hib)).and (csucR hF
    (qadd (qmul (qconst 3) hjb) (qdiv (qsub hib (qconst 40)) (qconst 48)))
    (qadd (qmul (qconst 3) hja) (qdiv (qsub hia (qconst 8)) (qconst 3))))
  exact ((qlt ha hb).and ((hloc.or hc1).or hc2)).of_eq fun _ => rfl

theorem cNN (hF : ComputableInPolyTime ea encodeThreeSAT F) :
    ComputableInPolyTime ea unaryUnit (fun x => NN (F x)) :=
  qmul (qconst 176) (qadd (cnv hF) (qmul (qconst 3) (cnm hF)))

end M

/-- The reduction's output, `redB`, is computable in polynomial time from the encoded 3-SAT instance. -/
theorem cred : ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) redB := by
  have hF : ComputableInPolyTime encodeThreeSAT encodeThreeSAT (fun F : ThreeSATInstance => F) :=
    computableInPolyTime_id _
  have hN := cNN hF
  have hbits := qbits hN
  have hframe := qapp (qapp (qrep (qlen hbits) true) (qconst [false])) hbits
  have hF1 : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeThreeSAT
      (fun q : ThreeSATInstance × ℕ => q.1) := qfst
  have hN1 := cNN hF1
  have hk : ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun q : ThreeSATInstance × ℕ => q.2) := qsnd
  have hent := centry hF1 (qdiv hk hN1) (qmod hk hN1)
  have hmat := (qmul hN hN).build_bool_list hent
  have h2 := qbits (qmul (qconst 2) hN)
  exact (qapp (qapp hframe hmat) h2).of_eq fun _ => rfl

end G43
