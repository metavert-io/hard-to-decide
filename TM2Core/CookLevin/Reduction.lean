/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): the polynomial-time TM2 layer.

Adapted from Google DeepMind's formal-papers (PaperLib), https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Lean v4.36.0), from the PaperLib modules
Computability/Complexity/CookLevin/{PolyTime, Reduction}
(the third of three files of Cook-Levin).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0; a copy is in
LICENSES/Apache-2.0.txt).
Changes made here: flattened from the module system (module, public and expose removed); tree-shaken to
the declarations used by Cook-Levin, 3-SAT to directed Hamiltonian cycle and the polynomial-time combinator
API; comments removed, except PaperLib's docstrings of the main declarations;
a module docstring added; private declarations made public (clashing names renamed with a _PL<n> suffix);
attributes other than simp removed; ported to Lean v4.33.1 and Mathlib v4.33.1 (the proof fixes this
needed are listed in docs/toolkits.md).
-/
import Mathlib
import TM2Core.CookLevin.Correctness

/-!
# Cook-Levin, part 3: every language in NP reduces to 3-SAT in polynomial time

`Computability.verifierTableauParams` is the tableau of a polynomial-time verifier run on an input `x`
and an unknown witness; `Computability.computableInPolyTime_verifierTableauInstance` computes its 3-SAT
instance from `x` in polynomial time; and `Computability.polyTimeManyOneReducible_of_inNP_threeSAT` is the
Cook-Levin theorem: every language `InNP ea L` over a finite alphabet reduces to `threeSATLanguage`
under `encodeThreeSAT`.
-/

section PLM51

section

namespace Computability

open Turing

lemma zipIdx_append_flatMap {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, List.flatMap_append]

lemma map_range_zipIdx {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
      (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

lemma pmap_range_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ List.range n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((List.range n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (Nat.zero_lt_succ m)
    have hpmap : (List.range (m + 1)).pmap f hmem =
        (List.range (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, Nat.zero_add,
        fTot, dif_pos hi]
    rw [hpmap, map_range_zipIdx fTot (m + 1) 0 k, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m + 1 := List.mem_range.mp hi
    simp only [Nat.zero_add, fTot, dif_pos hi']
    exact hFG i hi'

lemma map_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).map f =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

lemma pmap_finRange_zipIdx_flatMap {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ List.finRange n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)), k + i) =
      G i) :
    (((List.finRange n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).pmap f hmem =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)))
        (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact pmap_range_zipIdx_flatMap _ _ k F G hFG

lemma flatMap_const_length_zipIdx_flatMap {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F =
      (List.finRange n).flatMap fun t ↦ ((f t).zipIdx (k + t.1 * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [List.flatMap_cons, zipIdx_append_flatMap, hlen x, ih (k₀ + c),
        List.zipIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [List.zipIdx_cons, List.flatMap_cons, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [Nat.add_one_mul]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (List.finRange n) k]
  have hfin : (List.finRange n).zipIdx 0 = (List.finRange n).map fun t ↦ (t, t.1) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfin, List.flatMap_map]

lemma flatMap_const_length_zipIdx_range {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  rw [flatMap_const_length_zipIdx_flatMap f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hG t ht

lemma length_flatMap_const {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

/-- Instance-level `TableauParams tm` associated to an input `x : α` under `ea : α → List αΓ`,
given `M : MicroCompiled tm`, input/witness symbol embeddings `inL`/`inR`, acceptance predicate
`isAcceptSym`, certificate-length polynomial `q`, and macro-step time polynomial `pTime`. -/
def verifierTableauParams {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) : TableauParams tm where
  M := M
  inR := inR
  inR_injective := hinR
  isAcceptSym := isAcceptSym
  inSyms := (ea x).map inL
  Q := q.eval (ea x).length
  T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
  S := (ea x).length + q.eval (ea x).length +
    M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
  hS := by simp only [List.length_map]; exact le_rfl

@[simp] lemma verifierTableauParams_M {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).M = M := rfl

@[simp] lemma verifierTableauParams_inR {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inR = inR := rfl

@[simp] lemma verifierTableauParams_isAcceptSym {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym = isAcceptSym := rfl

@[simp] lemma verifierTableauParams_inSyms {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).inSyms = (ea x).map inL := rfl

@[simp] lemma verifierTableauParams_Q {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).Q = q.eval (ea x).length := rfl

@[simp] lemma verifierTableauParams_T {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).T =
      M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl

@[simp] lemma verifierTableauParams_S {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).S =
      (ea x).length + q.eval (ea x).length +
        M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd' [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst' [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma pmul' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma psub' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma plt' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

lemma peq' {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp' {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

noncomputable def compiledClauses {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (GadgetClause arity) :=
  (compileBoolRel R).1

lemma compiledClauses_eq {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    compiledClauses R = (compileBoolRel R).1 := rfl

lemma pencodeRel [Finite αΓ] {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (compiledClauses R) (fun i ↦ wires i x) (auxBase x)) :=
  computableInPolyTime_encodeGadget (compiledClauses R) wires auxBase hw ha

lemma pfinFlatMap [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, ComputableInPolyTime ea (id : List Bool → List Bool) (f k)) →
      ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => pconst' []
  | _ + 1, f, hf =>
    (papp' (hf 0) (pfinFlatMap (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

def finCascade {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else finCascade pred branch r (Nat.le_of_lt hr) x

lemma finCascade_eq {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.1 < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      finCascade pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [finCascade]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.1 ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [if_neg (by simp [hcr])]
      exact finCascade_eq pred branch r (Nat.le_of_lt hr) x c (by omega) hpred

lemma pfinCascade [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, ComputableInPolyTime ea encodeBool (pred c))
    (hbr : ∀ c, ComputableInPolyTime ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      ComputableInPolyTime ea (id : List Bool → List Bool) (finCascade pred branch r hr)
  | 0, _ => pconst' []
  | r + 1, hr =>
    ComputableInPolyTime.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (pfinCascade pred branch hpred hbr r (Nat.le_of_lt hr))

end LocalCombinators

section TableauPolyTime

lemma tableauGadgets_length_eq {tm : FinTM2} (P : TableauParams tm) :
    P.tableauGadgets.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 1 := by
  have hcell : ∀ k : Fin P.M.nK,
      ((List.finRange P.S).map fun j ↦ P.initCellGadget k j.1 j.2).length = P.S := by simp
  have hstep : ∀ t : Fin P.T, (P.stepGadgets t.1 t.2).length = 1 + P.M.nK + P.M.nK * P.S := by
    intro t
    rw [TableauParams.stepGadgets_def, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      length_flatMap_const _ _ P.S (fun _ _ ↦ by simp), List.length_finRange]
    omega
  rw [TableauParams.tableauGadgets_def, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_singleton, List.length_singleton,
    length_flatMap_const _ _ P.S (fun k _ ↦ hcell k), List.length_finRange,
    List.length_pmap, List.length_finRange,
    length_flatMap_const _ _ (1 + P.M.nK + P.M.nK * P.S) (fun t _ ↦ hstep t),
    List.length_finRange]

noncomputable def encSlot {N₀ : ℕ} (B : ℕ) (p : GSpec N₀ × ℕ) : List Bool :=
  encodeGadget (compiledClauses p.1.2.1) (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : MicroCompiled tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : Function.Injective inR) (isAcceptSym : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

abbrev vP (x : α) : TableauParams tm :=
  verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x

lemma polyTime_vP_Q :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).Q) :=
  computableInPolyTime_evalPoly_unary ea q

lemma polyTime_vP_T :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).T) :=
  (pmul' (pconst' M.maxDepth)
    (computableInPolyTime_evalPoly_unary ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
      simp [vP, Polynomial.eval_comp]

lemma polyTime_vP_S :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
  padd' (padd' (padd' (computableInPolyTime_length ea)
    (polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime))
    (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime)) (pconst' 1)

lemma polyTime_vP_rowStride :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).rowStride) :=
  (padd' (pconst' (microBCtrl M + microBSym M))
    (pmul' (pmul' (pconst' M.nK) (polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime))
      (pconst' (microBSym M)))).of_eq fun x ↦ by
        rw [TableauParams.rowStride_def]; simp [vP]

lemma polyTime_vP_numBaseVars :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars) :=
  (pmul' (padd' (polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime) (pconst' 1))
    (polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime)).of_eq fun x ↦ by
      rw [TableauParams.numBaseVars_def]

lemma initCellGadget_eq_in {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.inSyms.length) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj1)),
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_pos hk, dif_pos hj1]

lemma initCellGadget_eq_wit {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : j < P.inSyms.length + P.Q) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelWitnessCell P.M P.inR,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_pos hj2]

lemma initCellGadget_eq_none_ge {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.inSyms.length)
    (hj2 : ¬ j < P.inSyms.length + P.Q) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelFixSym P.M none,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_neg hj2]

lemma initCellGadget_eq_none_ne {tm : FinTM2} (P : TableauParams tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.initCellGadget k j hj =
      ⟨microBSym P.M, microRelFixSym P.M none,
        P.wiresCell 0 (Nat.zero_le _) k j hj⟩ := by
  rw [TableauParams.initCellGadget_def]; dsimp only
  rw [if_neg hk]

lemma polyTime_block1 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2).zipIdx 1).flatMap
        (encSlot (microAuxBound M inR isAcceptSym))) := by
  let B := microAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  refine (pfinFlatMap (m := M.nK)
    (fun k x ↦ (((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2).zipIdx
      (1 + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (encSlot B))
    fun k ↦ ?_).of_eq fun x ↦
    (flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2)
      (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (encSlot B)).symm
  let eaJ := encodeProdList ea unaryUnit
  have hx : ComputableInPolyTime eaJ ea Prod.fst := pfst'
  have hj : ComputableInPolyTime eaJ unaryUnit Prod.snd := psnd'
  let cellWire (p : α × ℕ) (i : Fin (microBSym M)) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 k.1 p.2 i.1
  have hwCell (i : Fin (microBSym M)) :
      ComputableInPolyTime eaJ unaryUnit (fun p : α × ℕ ↦ cellWire p i) :=
    (padd' (pconst' (microBCtrl M + microBSym M))
      (padd' (pmul' (padd' (pmul' (pconst' k.1) (hx.comp hS)) hj)
        (pconst' (microBSym M))) (pconst' i.1))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [TableauParams.cellVar_def]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (1 + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B
  have haux : ComputableInPolyTime eaJ unaryUnit auxSlot :=
    padd' (hx.comp hN0)
      (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' k.1) (hx.comp hS))) hj) (pconst' B))
  have hNone := pencodeRel (microRelFixSym M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := pencodeRel (microRelWitnessCell M inR) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : ComputableInPolyTime eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        finCascade (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ encodeGadget (compiledClauses (microRelFixSym M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine pfinCascade _ _ (fun c ↦ ?_)
      (fun c ↦ pencodeRel (microRelFixSym M (some c)) (fun i p ↦ cellWire p i) auxSlot hwCell
        haux) M.C le_rfl
    have hmap : ComputableInPolyTime ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((computableInPolyTime_id (id : List αΓ → List αΓ)).comp
        (computableInPolyTime_map (fun a : αΓ ↦ decide (inL a = c)))).reencode fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp computableInPolyTime_list_getD
  have hBody := ComputableInPolyTime.ite (pconst' (decide (k = M.eK tm.k₀)))
    (ComputableInPolyTime.ite (plt' hj (hx.comp hn)) hInputSym
      (ComputableInPolyTime.ite (plt' hj (padd' (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.build_flatMap_bool hBody).of_eq fun x ↦ ?_
  symm
  refine map_finRange_zipIdx_flatMap
    (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2)
    (1 + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encSlot B) _ fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR isAcceptSym q pTime x
  let kP : Fin P.M.nK := ⟨k.1, k.2⟩
  change encSlot B (P.initCellGadget kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.inSyms.length := by simp [P, vP, hj1]
      rw [initCellGadget_eq_in P kP j hj_lt hk' hj1']
      dsimp only [encSlot, cellWire, auxSlot, Function.comp_apply]
      rw [if_pos (decide_eq_true hk), if_pos (decide_eq_true hj1)]
      symm
      refine (finCascade_eq _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
        fun c' ↦ ?_).trans ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
      · have hsym : P.inSyms[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ (TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.inSyms.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.inSyms.length + P.Q := by simp [P, vP, hj2]
        rw [initCellGadget_eq_wit P kP j hj_lt hk' hj1' hj2']
        dsimp only [encSlot, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_pos hd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.inSyms.length + P.Q) := by simp [P, vP, hj2]
        rw [initCellGadget_eq_none_ge P kP j hj_lt hk' hj1' hj2']
        dsimp only [encSlot, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_neg hnd2]
        exact congrArg (fun w ↦ encodeGadget _ w _)
          (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [initCellGadget_eq_none_ne P kP j hj_lt hk']
    dsimp only [encSlot, cellWire, auxSlot, Function.comp_apply]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [if_neg hnd]
    exact congrArg (fun w ↦ encodeGadget _ w _)
      (funext fun i ↦ TableauParams.wiresCell_val P 0 (Nat.zero_le _) kP j hj_lt i)

def stepStartIdx (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S +
    ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)

def stepCellWireVal (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (microBCtrl M + 4 * microBSym M)) : ℕ :=
  let P := vP ea M inL inR hinR isAcceptSym q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.1 < microBCtrl M then P.ctrlVar t i.1
  else if i.1 < microBCtrl M + microBSym M then P.cellVar t k.1 (j - 1) (i.1 - microBCtrl M)
  else if i.1 < microBCtrl M + 2 * microBSym M then
    P.cellVar t k.1 j (i.1 - (microBCtrl M + microBSym M))
  else if i.1 < microBCtrl M + 3 * microBSym M then
    P.cellVar t k.1 jRight (i.1 - (microBCtrl M + 2 * microBSym M))
  else P.cellVar (t + 1) k.1 j (i.1 - (microBCtrl M + 3 * microBSym M))

noncomputable def stepCellEncItem (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
  let aux := P.numBaseVars +
    (stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.1 * P.S + j) *
      microAuxBound M inR isAcceptSym
  let w := fun i ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      encodeGadget (compiledClauses (microRelCell M k true true)) w aux
    else encodeGadget (compiledClauses (microRelCell M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      encodeGadget (compiledClauses (microRelCell M k false true)) w aux
    else encodeGadget (compiledClauses (microRelCell M k false false)) w aux

lemma polyTime_stepCellPart :
    ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        (List.range (vP ea M inL inR hinR isAcceptSym q pTime p.1).S).flatMap fun j ↦
          stepCellEncItem ea M inL inR hinR isAcceptSym q pTime k p j) := by
  let B := microAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSP : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let eaTJ := encodeProdList eaT unaryUnit
  refine pfinFlatMap _ fun k ↦ ?_
  have hCellBody : ComputableInPolyTime eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        stepCellEncItem ea M inL inR hinR isAcceptSym q pTime k q0.1 q0.2) := by
    have hp : ComputableInPolyTime eaTJ eaT Prod.fst := pfst'
    have hj : ComputableInPolyTime eaTJ unaryUnit Prod.snd := psnd'
    have hx' : ComputableInPolyTime eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : ComputableInPolyTime eaTJ unaryUnit (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 ↦ (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).rowStride) := hx'.comp hRS
    have hjR : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      ComputableInPolyTime.ite (plt' (padd' hj (pconst' 1)) hS') (padd' hj (pconst' 1)) hj
    have hw (i : Fin (microBCtrl M + 4 * microBSym M)) :
        ComputableInPolyTime eaTJ unaryUnit
          (fun q0 ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) := by
      dsimp only [stepCellWireVal]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : ComputableInPolyTime eaTJ unaryUnit tF)
          (hjF : ComputableInPolyTime eaTJ unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaTJ unaryUnit
            (fun q0 ↦
              (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).cellVar (tF q0) k.1 (jF q0) b) :=
        (padd' (padd' (pmul' htF hRS') (pconst' (microBCtrl M + microBSym M)))
          (padd' (pmul' (padd' (pmul' (pconst' k.1) hS') hjF) (pconst' (microBSym M)))
            (pconst' b))).of_eq fun _ ↦ by
              rw [TableauParams.cellVar_def]
              dsimp only [vP, verifierTableauParams]
              omega
      split_ifs
      · exact (padd' (pmul' ht' hRS') (pconst' i.1)).of_eq fun _ ↦ by
          rw [TableauParams.ctrlVar_def]
      · exact mkCell _ _ ht' (psub' hj (pconst' 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (padd' ht' (pconst' 1)) hj _
    have haux : ComputableInPolyTime eaTJ unaryUnit
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).numBaseVars +
            (stepStartIdx ea M inL inR hinR isAcceptSym q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime q0.1.1).S + q0.2) * B) :=
      padd' (hx'.comp hN0)
        (pmul' (padd' (padd' (padd' (padd' (hp.comp hSlotT) (pconst' 1)) (pconst' M.nK))
          (pmul' (pconst' k.1) hS')) hj) (pconst' B))
    let encG (z l : Bool) :=
      pencodeRel (microRelCell M k z l)
        (fun i q0 ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k q0 i) _ hw haux
    exact (ComputableInPolyTime.ite (peq' hj (pconst' 0))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG true true) (encG true false))
      (ComputableInPolyTime.ite (peq' (padd' hj (pconst' 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [stepCellEncItem, B]
  exact hSP.build_flatMap_bool hCellBody

lemma polyTime_block3 :
    ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2).zipIdx
        (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x)).flatMap
        (encSlot (microAuxBound M inR isAcceptSym))) := by
  let B := microAuxBound M inR isAcceptSym
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hs3 : ComputableInPolyTime ea unaryUnit
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime) :=
    padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1))
  have hStepLen : ComputableInPolyTime ea unaryUnit
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) :=
    padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)
  let eaT := encodeProdList ea unaryUnit
  have hxT : ComputableInPolyTime eaT ea Prod.fst := pfst'
  have htT : ComputableInPolyTime eaT unaryUnit Prod.snd := psnd'
  have hSlotT : ComputableInPolyTime eaT unaryUnit
      (fun p : α × ℕ ↦ stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) :=
    padd' (hxT.comp hs3) (pmul' htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.1 < microBCtrl M then P.ctrlVar p.2 i.1
    else if i.1 < microBCtrl M + microBSym M then P.headVar p.2 (i.1 - microBCtrl M)
    else P.ctrlVar (p.2 + 1) (i.1 - (microBCtrl M + microBSym M))
  have hwCtrlStep (i : Fin (2 * microBCtrl M + microBSym M)) :
      ComputableInPolyTime eaT unaryUnit (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.1)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.1 - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (pmul' (padd' htT (pconst' 1)) (hxT.comp hRS))
        (pconst' (i.1 - (microBCtrl M + microBSym M)))).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
  have hCtrlPart := pencodeRel (microRelCtrl M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S)) * B)
    hwCtrlStep (padd' (hxT.comp hN0) (pmul' hSlotT (pconst' B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (microBCtrl M + 2 * microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
    if i.1 < microBCtrl M then P.ctrlVar p.2 i.1
    else if i.1 < microBCtrl M + microBSym M then P.headVar p.2 (i.1 - microBCtrl M)
    else P.cellVar p.2 k.1 0 (i.1 - (microBCtrl M + microBSym M))
  have hHeadPart : ComputableInPolyTime eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        encodeGadget (compiledClauses (microRelHead M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
            (stepStartIdx ea M inL inR hinR isAcceptSym q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S) +
              1 + k.1) * B)) := by
    refine pfinFlatMap _ fun k ↦ pencodeRel (microRelHead M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (padd' (hxT.comp hN0) (pmul' (padd' (padd' hSlotT (pconst' 1)) (pconst' k.1)) (pconst' B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (padd' (pmul' htT (hxT.comp hRS)) (pconst' i.1)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS)) (pconst' (microBCtrl M)))
        (pconst' (i.1 - microBCtrl M))).of_eq fun _ ↦ by
        rw [TableauParams.headVar_def]; rfl
    · exact (padd' (padd' (pmul' htT (hxT.comp hRS))
        (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' k.1) (hxT.comp hS)) (pconst' (microBSym M)))
          (pconst' (i.1 - (microBCtrl M + microBSym M))))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  have hCellPart := polyTime_stepCellPart ea M inL inR hinR isAcceptSym q pTime
  refine (hT.build_flatMap_bool (papp' (papp' hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T,
      ((vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    intro t
    rw [TableauParams.stepGadgets_def, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, verifierTableauParams_M]
    omega
  refine flatMap_const_length_zipIdx_range
    (fun t : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).T ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2) hstep_len
    (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x) (encSlot B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t ht =
      [⟨2 * microBCtrl M + microBSym M, microRelCtrl M,
        (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCtrlStep t ht⟩] ++
      ((List.finRange M.nK).map fun k ↦
        (⟨microBCtrl M + 2 * microBSym M, microRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (Nat.le_of_lt ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) ++
      ((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, microRelCell M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.1 j.2⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars)) := by
    rw [TableauParams.stepGadgets_def]; rfl
  rw [hsplit, zipIdx_append_flatMap, zipIdx_append_flatMap]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  congr 1
  · congr 1
    · simp only [List.zipIdx_singleton, List.flatMap_singleton, encSlot]
      congr 2; funext i
      refine (TableauParams.wiresCtrlStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP, verifierTableauParams]
      by_cases h1 : i.1 < microBCtrl M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.1 < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
    · have hhd := map_finRange_zipIdx_flatMap
        (fun k : Fin M.nK ↦ (⟨microBCtrl M + 2 * microBSym M, microRelHead M k,
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresHeadCheck t (Nat.le_of_lt ht) k⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
        (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + 1) (encSlot B)
        (fun k ↦ if hk : k < M.nK then
          encodeGadget (compiledClauses (microRelHead M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, encSlot]
          congr 2; funext i
          refine (TableauParams.wiresHeadCheck_val (vP ea M inL inR hinR isAcceptSym q pTime x)
            t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP, verifierTableauParams]
          by_cases h1 : i.1 < microBCtrl M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.1 < microBCtrl M + microBSym M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.1) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      have hfin : (List.finRange M.nK).flatMap (fun k ↦
          encodeGadget (compiledClauses (microRelHead M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
              (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                1 + k.1) * B)) =
          (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            encodeGadget (compiledClauses (microRelHead M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
                (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
                  1 + q0.1.1) * B) := by
        rw [List.map_id, hz, List.flatMap_map]
      rw [hfin]
      symm
      exact map_finRange_zipIdx_flatMap id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [flatMap_const_length_zipIdx_flatMap (n := M.nK)
      (c := (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (fun k : Fin M.nK ↦
        (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
          (⟨microBCtrl M + 4 * microBSym M, microRelCell M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
            (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.1 j.2⟩ :
              GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (fun _ ↦ by rw [List.length_map, List.length_finRange])
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) + (1 + M.nK))
      (encSlot B)]
    refine List.flatMap_congr fun k _ ↦ ?_
    refine map_finRange_zipIdx_flatMap
      (fun j : Fin (vP ea M inL inR hinR isAcceptSym q pTime x).S ↦
        (⟨microBCtrl M + 4 * microBSym M, microRelCell M k (j.1 == 0)
          (j.1 + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S),
          (vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j.1 j.2⟩ :
            GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars))
      (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
        (1 + M.nK) + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S)
      (encSlot B) _ fun j hj ↦ ?_
    dsimp only [encSlot, stepCellEncItem]
    have haux_eq :
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              (1 + M.nK) + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) * B =
        (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          (stepStartIdx ea M inL inR hinR isAcceptSym q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR isAcceptSym q pTime x).S + j) *
            microAuxBound M inR isAcceptSym := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR isAcceptSym q pTime x).wiresCellStep t ht k j hj) i).1) =
        fun i ↦ stepCellWireVal ea M inL inR hinR isAcceptSym q pTime k ((x, t), j) i := by
      funext i
      refine (TableauParams.wiresCellStep_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [stepCellWireVal, vP, verifierTableauParams]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (microBCtrl M + 4 * microBSym M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        encodeGadget (compiledClauses (microRelCell M k z l)) w1 a1 =
        encodeGadget (compiledClauses (microRelCell M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_pos (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_neg hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_pos (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR isAcceptSym q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR isAcceptSym q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_neg hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

/-- Unconditional polynomial-time computability of
`x ↦ (verifierTableauParams ... x).tableauInstance` from any finite-alphabet encoding
`ea : α → List αΓ` into `encodeThreeSAT`. -/
theorem computableInPolyTime_verifierTableauInstance :
    ComputableInPolyTime ea encodeThreeSAT
      (fun x ↦
        (verifierTableauParams ea M inL inR hinR isAcceptSym q pTime x).tableauInstance) := by
  let B := microAuxBound M inR isAcceptSym
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (ea x).length) :=
    computableInPolyTime_length ea
  have hQ := polyTime_vP_Q ea M inL inR hinR isAcceptSym q pTime
  have hT := polyTime_vP_T ea M inL inR hinR isAcceptSym q pTime
  have hS := polyTime_vP_S ea M inL inR hinR isAcceptSym q pTime
  have hRS := polyTime_vP_rowStride ea M inL inR hinR isAcceptSym q pTime
  have hN0 := polyTime_vP_numBaseVars ea M inL inR hinR isAcceptSym q pTime
  have hLenGs : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).tableauGadgets.length) :=
    (padd' (padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS))
      (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))) (pconst' 1)).of_eq
      fun x ↦ (tableauGadgets_length_eq (vP ea M inL inR hinR isAcceptSym q pTime x)).symm
  have hHeader : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeUnaryNat ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
        (vP ea M inL inR hinR isAcceptSym q pTime x).tableauGadgets.length * B)) :=
    (padd' hN0 (pmul' hLenGs (pconst' B))).comp computableInPolyTime_encodeUnaryNat
  have hBlk0 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (compiledClauses (microRelInitCtrl M))
        (fun i ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.1)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + 0 * B)) :=
    pencodeRel (microRelInitCtrl M)
      (fun i x ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).ctrlVar 0 i.1) _
      (fun i ↦ (pconst' i.1).of_eq fun _ ↦ by simp [TableauParams.ctrlVar_def])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := polyTime_block1 ea M inL inR hinR isAcceptSym q pTime
  have hBlk2 : ComputableInPolyTime ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange ((vP ea M inL inR hinR isAcceptSym q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.1 hr)
        fun r _ ↦ by have := r.2; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S)).flatMap (encSlot B)) := by
    let eaR := encodeProdList ea unaryUnit
    have hxR : ComputableInPolyTime eaR ea Prod.fst := pfst'
    have hrR : ComputableInPolyTime eaR unaryUnit Prod.snd := psnd'
    let wWB (p : α × ℕ) (i : Fin (microBSym M + microBSym M)) : ℕ :=
      let P := vP ea M inL inR hinR isAcceptSym q pTime p.1
      if i.1 < microBSym M then P.cellVar 0 (M.eK tm.k₀).1 ((ea p.1).length + p.2) i.1
      else P.cellVar 0 (M.eK tm.k₀).1 ((ea p.1).length + (p.2 + 1)) (i.1 - microBSym M)
    have hwWB (i : Fin (microBSym M + microBSym M)) :
        ComputableInPolyTime eaR unaryUnit (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : ComputableInPolyTime eaR unaryUnit jF) (b : ℕ) :
          ComputableInPolyTime eaR unaryUnit
            (fun p ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).cellVar 0 (M.eK tm.k₀).1
              (jF p) b) :=
        (padd' (pconst' (microBCtrl M + microBSym M))
          (padd' (pmul' (padd' (pmul' (pconst' (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
            (pconst' (microBSym M))) (pconst' b))).of_eq fun _ ↦ by
          rw [TableauParams.cellVar_def]; simp [vP]; omega
      split_ifs
      · exact mkC _ (padd' (hxR.comp hn) hrR) i.1
      · exact mkC _ (padd' (hxR.comp hn) (padd' hrR (pconst' 1))) (i.1 - microBSym M)
    have hauxWB : ComputableInPolyTime eaR unaryUnit
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR isAcceptSym q pTime p.1).numBaseVars +
          (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime p.1).S + p.2) * B) :=
      padd' (hxR.comp hN0)
        (pmul' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) (hxR.comp hS))) hrR) (pconst' B))
    refine ((psub' hQ (pconst' 1)).build_flatMap_bool
      (pencodeRel (microRelWitnessBlank M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq fun x ↦ ?_
    symm
    refine pmap_finRange_zipIdx_flatMap
      (fun r hr ↦ (vP ea M inL inR hinR isAcceptSym q pTime x).witnessBlankGadget r.1 hr)
      (fun r _ ↦ by have := r.2; omega)
      (1 + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) (encSlot B) _ fun r hr ↦ ?_
    dsimp only [encSlot]; rw [TableauParams.witnessBlankGadget_def]; dsimp only
    congr 2; funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wWB]
    by_cases hi : i.1 < microBSym M
    · have hi' : i.1 < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, List.length_map]; rfl
    · have hi' : ¬ (i.1 < microBSym (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      refine (TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, verifierTableauParams_M, verifierTableauParams_inSyms, List.length_map]; rfl
  have hBlk3 := polyTime_block3 ea M inL inR hinR isAcceptSym q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : ComputableInPolyTime ea unaryUnit s4 :=
    padd' (padd' (padd' (pconst' 1) (pmul' (pconst' M.nK) hS)) (psub' hQ (pconst' 1)))
      (pmul' hT (padd' (pconst' (1 + M.nK)) (pmul' (pconst' M.nK) hS)))
  let wAcc (x : α) (i : Fin (microBCtrl M + microBSym M)) : ℕ :=
    let P := vP ea M inL inR hinR isAcceptSym q pTime x
    if i.1 < microBCtrl M then P.ctrlVar P.T i.1
    else P.cellVar P.T (M.eK tm.k₁).1 0 (i.1 - microBCtrl M)
  have hBlk4 : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget (compiledClauses (microRelAccept M isAcceptSym))
        (wAcc x) ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars + s4 x * B)) := by
    refine pencodeRel (microRelAccept M isAcceptSym)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (padd' hN0 (pmul' hs4 (pconst' B)))
    dsimp only [wAcc]
    split_ifs
    · exact (padd' (pmul' hT hRS) (pconst' i.1)).of_eq fun _ ↦ by
        rw [TableauParams.ctrlVar_def]
    · exact (padd' (padd' (pmul' hT hRS) (pconst' (microBCtrl M + microBSym M)))
        (padd' (pmul' (pmul' (pconst' (M.eK tm.k₁).1) hS) (pconst' (microBSym M)))
          (pconst' (i.1 - microBCtrl M)))).of_eq fun _ ↦ by
        rw [TableauParams.cellVar_def]; simp [vP]; omega
  have hAll := papp' hHeader (papp' (papp' (papp' (papp' hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
  refine hAll.of_encode_eq fun x ↦ ?_
  change encodeThreeSAT (vP ea M inL inR hinR isAcceptSym q pTime x).tableauInstance = _
  rw [TableauParams.tableauInstance_def, encode_instGadgetList]
  congr 1
  have hslot_fn : (fun p : GSpec (vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars × ℕ ↦
      encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1)
        ((vP ea M inL inR hinR isAcceptSym q pTime x).numBaseVars +
          p.2 * microAuxBound (vP ea M inL inR hinR isAcceptSym q pTime x).M
            (vP ea M inL inR hinR isAcceptSym q pTime x).inR
            (vP ea M inL inR hinR isAcceptSym q pTime x).isAcceptSym)) = encSlot B := by
    funext p; dsimp only [encSlot]; rw [compiledClauses_eq]; rfl
  rw [hslot_fn, TableauParams.tableauGadgets_def, zipIdx_append_flatMap, zipIdx_append_flatMap,
    zipIdx_append_flatMap, zipIdx_append_flatMap]
  have hcell_len : ((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).M.nK).flatMap
      fun k ↦ (List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR isAcceptSym q pTime x).initCellGadget k j.1 j.2).length =
      M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S := by
    rw [length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]; rfl
  have hstep_len : ((List.finRange (vP ea M inL inR hinR isAcceptSym q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR isAcceptSym q pTime x).stepGadgets t.1 t.2).length =
      (vP ea M inL inR hinR isAcceptSym q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) := by
    refine (length_flatMap_const _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR isAcceptSym q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [List.length_finRange])
    rw [TableauParams.stepGadgets_def, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      length_flatMap_const _ _ (vP ea M inL inR hinR isAcceptSym q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, verifierTableauParams_M]
    omega
  simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
    List.length_finRange, hstep_len, Nat.zero_add]
  congr 1
  · congr 1
    · congr 1
      simp only [List.zipIdx_singleton, List.flatMap_singleton, encSlot]
      congr 2
  · simp only [List.zipIdx_singleton, List.flatMap_singleton, encSlot]
    congr 2
    funext i
    rw [TableauParams.appendWires_def]
    dsimp only [wAcc]
    by_cases hi : i.1 < microBCtrl M
    · have hi' : i.1 < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      exact TableauParams.wiresCtrl_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl ⟨i.1, hi'⟩
    · have hi' : ¬ (i.1 < microBCtrl (vP ea M inL inR hinR isAcceptSym q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      exact TableauParams.wiresCell_val (vP ea M inL inR hinR isAcceptSym q pTime x)
        (vP ea M inL inR hinR isAcceptSym q pTime x).T le_rfl _ 0 _ _

end TableauPolyTime

end Computability

end

end PLM51

section PLM54

section

namespace Computability

open Turing StateTransition

/-- **Cook–Levin Theorem (General Finite-Alphabet Reduction)**: any language `L : Set α` belonging
to `InNP ea` over a finite alphabet `αΓ` polynomial-time many-one reduces to canonical 3-SAT
(`threeSATLanguage` under `encodeThreeSAT`). -/
theorem polyTimeManyOneReducible_of_inNP_threeSAT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    PolyTimeManyOneReducible ea encodeThreeSAT L threeSATLanguage := by
  rcases inNP_iff.mp hL with ⟨q, V, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let M : MicroCompiled MV.tm := compileFinTM2 MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.inSym (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let f : α → ThreeSATInstance := fun x ↦
    (verifierTableauParams ea M inL inR hinR isAcceptSym q MV.time x).tableauInstance
  refine polyTimeManyOneReducible_iff.mpr
    ⟨f, computableInPolyTime_verifierTableauInstance ea M inL inR hinR isAcceptSym q MV.time, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.pcMain, M.vInit,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (isAcceptSym sym = true ↔ V (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le :
        (encodeProdList ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.monotone_eval_nat hlen_le)
    have hmap : ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym =
        (ea x).map inL ++ w.map inR := by
      rw [encodeProdList_apply, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym else [])
    let res0 :=
      (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by
        dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [isAcceptSym]
      rw [hs]
      simp [Equiv.apply_symm_apply]
  intro x
  rw [hVL x, mem_threeSATLanguage_iff]
  dsimp only [f]
  rw [TableauParams.tableauInstance_isSatisfiable_iff]
  constructor
  · rintro ⟨w, hw, hV⟩
    obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x w hw
    exact ⟨w, hw, hpc, sym, hhd, hacc.mpr hV⟩
  · rintro ⟨w, hw, hpc, sym, hhd, hacc⟩
    obtain ⟨_, sym', hhd', hacc'⟩ := hrun x w hw
    have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
    exact ⟨w, hw, hacc'.mp (hsym ▸ hacc)⟩

end Computability

end

end PLM54
