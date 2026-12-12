/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
The one-line combinator lemmas `pfst` ... `pgetD` below restate helper lemmas of the same names that PaperLib's
complexity files define privately (Google DeepMind's formal-papers, Apache License 2.0; see NOTICE).
-/
import MO314508.M3

/-!
# mo-314508, part 4: the reduction map is computable in polynomial time
-/

namespace MO314508

open Computability Turing

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

theorem psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

theorem pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

theorem padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

theorem pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

theorem psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

theorem pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

theorem pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

theorem ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

theorem plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

theorem peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

theorem pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

theorem cpt_card : ComputableInPolyTime Digraph.encodeFinDigraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length Digraph.encodeFinDigraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [Digraph.length_encodeFinDigraph, Nat.sqrt_eq]

/-- The Boolean entry `k` of the gadget's adjacency matrix. -/
noncomputable def gEntry (I : Digraph.FinDigraph) (k : ℕ) : Bool :=
  !(decide (k / (8 * I.1 + 1) = k % (8 * I.1 + 1))) &&
  ((decide (k / (8 * I.1 + 1) < 4 * I.1) && decide (k % (8 * I.1 + 1) < 4 * I.1) &&
      decide (k / (8 * I.1 + 1) / 4 = k % (8 * I.1 + 1) / 4) &&
      (decide (k / (8 * I.1 + 1) + 1 = k % (8 * I.1 + 1)) ||
        decide (k % (8 * I.1 + 1) + 1 = k / (8 * I.1 + 1)))) ||
   (decide (k / (8 * I.1 + 1) < 4 * I.1) && decide (k % (8 * I.1 + 1) < 4 * I.1) &&
      !(decide (k / (8 * I.1 + 1) / 4 = k % (8 * I.1 + 1) / 4)) &&
      ((decide (k / (8 * I.1 + 1) % 4 = 3) && decide (k % (8 * I.1 + 1) % 4 = 0) &&
          (Digraph.encodeFinDigraph I).getD
            (k / (8 * I.1 + 1) / 4 * I.1 + k % (8 * I.1 + 1) / 4) false) ||
        (decide (k % (8 * I.1 + 1) % 4 = 3) && decide (k / (8 * I.1 + 1) % 4 = 0) &&
          (Digraph.encodeFinDigraph I).getD
            (k % (8 * I.1 + 1) / 4 * I.1 + k / (8 * I.1 + 1) / 4) false))) ||
   (decide (4 * I.1 ≤ k / (8 * I.1 + 1)) && decide (4 * I.1 ≤ k % (8 * I.1 + 1)) &&
      decide (k / (8 * I.1 + 1) ≤ 8 * I.1) && decide (k % (8 * I.1 + 1) ≤ 8 * I.1) &&
      (decide (k / (8 * I.1 + 1) + 1 = k % (8 * I.1 + 1)) ||
        decide (k % (8 * I.1 + 1) + 1 = k / (8 * I.1 + 1)) ||
        (decide (k / (8 * I.1 + 1) = 4 * I.1) && decide (k % (8 * I.1 + 1) = 8 * I.1)) ||
        (decide (k % (8 * I.1 + 1) = 4 * I.1) && decide (k / (8 * I.1 + 1) = 8 * I.1)))))

theorem encode_gadget (I : Digraph.FinDigraph) :
    OMA.S_mo_314508.encodeGraph (gGraph I.1 (arcs I)) =
      (List.range ((8 * I.1 + 1) * (8 * I.1 + 1))).map (gEntry I) := by
  refine List.ext_getElem (by rw [length_encodeGraph]; simp) fun k hk1 _ => ?_
  rw [length_encodeGraph] at hk1
  have hpos : 0 < 8 * I.1 + 1 := by omega
  let x : Fin (8 * I.1 + 1) := ⟨k / (8 * I.1 + 1), Nat.div_lt_of_lt_mul hk1⟩
  let y : Fin (8 * I.1 + 1) := ⟨k % (8 * I.1 + 1), Nat.mod_lt k hpos⟩
  have hmul : x.1 * (8 * I.1 + 1) + y.1 = k := by
    simp only [x, y]; rw [Nat.mul_comm]; exact Nat.div_add_mod k (8 * I.1 + 1)
  have hget := Digraph.encodeFinDigraph_getElem (asDigraph (gGraph I.1 (arcs I))) x y
  simp only [asDigraph, hmul] at hget
  simp only [encodeGraph_eq, asDigraph]
  rw [hget]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simp only [List.getElem_map, List.getElem_range]
  simp only [gGraph, gAdj, arcs, gEntry, x, y, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ne_eq]
  simp only [and_assoc, or_assoc]

/-- The reduction map is computable in polynomial time, from `Digraph.encodeFinDigraph` to bit strings. -/
theorem cpt_reduceMap :
    ComputableInPolyTime Digraph.encodeFinDigraph (id : List Bool → List Bool) reduceMap := by
  let enc := encodeProdList Digraph.encodeFinDigraph unaryUnit
  have hD : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : Digraph.FinDigraph × ℕ ↦ Digraph.encodeFinDigraph q.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hk : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.2) := psnd
  have hn : ComputableInPolyTime enc unaryUnit (fun q : Digraph.FinDigraph × ℕ ↦ q.1.1) :=
    pfst.comp cpt_card
  have hN := padd (pmul (pconst 8) hn) (pconst 1)
  have h4n := pmul (pconst 4) hn
  have h8n := pmul (pconst 8) hn
  have hx := pdiv hk hN
  have hy := pmod hk hN
  have hx4 := pdiv hx (pconst 4)
  have hy4 := pdiv hy (pconst 4)
  have hxm := pmod hx (pconst 4)
  have hym := pmod hy (pconst 4)
  have hsame := (((plt hx h4n).and (plt hy h4n)).and (peq hx4 hy4)).and
    ((peq (padd hx (pconst 1)) hy).or (peq (padd hy (pconst 1)) hx))
  have hcross := (((plt hx h4n).and (plt hy h4n)).and (peq hx4 hy4).not).and
    ((((peq hxm (pconst 3)).and (peq hym (pconst 0))).and
        (pgetD hD (padd (pmul hx4 hn) hy4))).or
      (((peq hym (pconst 3)).and (peq hxm (pconst 0))).and
        (pgetD hD (padd (pmul hy4 hn) hx4))))
  have hcyc := ((((ple h4n hx).and (ple h4n hy)).and (ple hx h8n)).and (ple hy h8n)).and
    ((((peq (padd hx (pconst 1)) hy).or (peq (padd hy (pconst 1)) hx)).or
      ((peq hx h4n).and (peq hy h8n))).or ((peq hy h4n).and (peq hx h8n)))
  have hentry := (peq hx hy).not.and ((hsame.or hcross).or hcyc)
  have hN0 : ComputableInPolyTime Digraph.encodeFinDigraph unaryUnit (fun I ↦ 8 * I.1 + 1) :=
    padd (pmul (pconst 8) cpt_card) (pconst 1)
  have hcore : ComputableInPolyTime Digraph.encodeFinDigraph (id : List Bool → List Bool)
      (fun I ↦ OMA.S_mo_314508.encodeGraph (gGraph I.1 (arcs I))) :=
    ((pmul hN0 hN0).build_bool_list hentry).of_eq fun I ↦ by
      rw [encode_gadget]; rfl
  refine (ComputableInPolyTime.ite (ple (pconst 3) cpt_card) hcore
    (pconst (eb := (id : List Bool → List Bool)) [])).of_eq fun I ↦ ?_
  by_cases h3 : 3 ≤ I.1 <;> simp [reduceMap, h3]

end MO314508
