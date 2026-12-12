/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): the polynomial-time TM2 layer.

Adapted from Google DeepMind's formal-papers (PaperLib), https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Lean v4.36.0), from the PaperLib modules
Computability/Complexity/NotAllEqualSAT/{Defs (parts), PolyTime} and
Computability/Complexity/ThreeSAT.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0; a copy is in
LICENSES/Apache-2.0.txt).
Changes made here: flattened from the module system (module, public and expose removed); tree-shaken to
the declarations used by Cook-Levin, 3-SAT to directed Hamiltonian cycle and the polynomial-time combinator
API; comments removed, except PaperLib's docstrings of the main declarations and of structure fields;
a module docstring added; private declarations made public (clashing names renamed with a _PL<n> suffix);
attributes other than simp removed; ported to Lean v4.33.1 and Mathlib v4.33.1 (the proof fixes this
needed are listed in docs/toolkits.md).
-/
import Mathlib
import TM2Core.Digraph

/-!
# 3-SAT: instances, their encoding, and Boolean-relation gadgets

* `Computability.ThreeSATInstance` (a number of variables and a list of clauses of three literals),
  `ThreeSATInstance.IsSatisfiable`, the language `Computability.threeSATLanguage`, and its bit-string
  encoding `Computability.encodeThreeSAT` (numbers in unary, `Computability.encodeUnaryNat`: `1^k 0`).
* Reading an encoded instance in polynomial time: `computableInPolyTime_numVars_threeSAT`,
  `computableInPolyTime_numClauses_threeSAT`, and the variable and polarity of each literal of each clause
  (`clauseLit1Var`, `clauseLit1Pol`, …, with their `computableInPolyTime_clauseLit…` theorems).
* `Computability.compileBoolRel` and `Computability.instGadgetList`: Boolean relations compiled into
  equisatisfiable 3-CNF gadgets, as Cook-Levin uses them.
* `ComputableInPolyTime.of_encode_eq`: change the output encoding of a polynomial-time map.
-/

section PLM44

section

namespace Computability

/-- Prefix-free unary encoding of `k : ℕ` as `k` `true` bits followed by `false` (`1^k 0`). -/
def encodeUnaryNat (k : ℕ) : List Bool := List.replicate k true ++ [false]

lemma encodeUnaryNat_def (k : ℕ) : encodeUnaryNat k = List.replicate k true ++ [false] := rfl

@[simp] lemma length_encodeUnaryNat (k : ℕ) : (encodeUnaryNat k).length = k + 1 := by
  simp [encodeUnaryNat]

end Computability

end

end PLM44

section PLM45

section

namespace Computability

/-- Output-encoding transfer: if `g : α → List βΓ` is computable in polynomial time under `(ea, id)`
and agrees pointwise with `eb ∘ f`, then `f` is computable in polynomial time under `(ea, eb)`. -/
theorem ComputableInPolyTime.of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst_PL45 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL45 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL45 [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma peq_PL45 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp_PL45 {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

lemma pgetD_PL45 {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

def falseBefore (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD q false))).length

lemma falseBefore_def (L : List Bool) (p : ℕ) :
    falseBefore L p = ((List.range p).filter (fun q ↦ !(L.getD q false))).length := rfl

def nthUnaryToken (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length

lemma nthUnaryToken_def (L : List Bool) (r : ℕ) :
    nthUnaryToken L r =
      ((List.range L.length).filter
        (fun p ↦ L.getD p false && decide (falseBefore L p = r))).length := rfl

lemma list_range_add_PL45 (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

lemma getD_encodeUnaryNat_append_lt (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (encodeUnaryNat k ++ rest).getD q false = true := by
  rw [encodeUnaryNat_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

lemma getD_encodeUnaryNat_append_eq (k : ℕ) (rest : List Bool) :
    (encodeUnaryNat k ++ rest).getD k false = false := by
  rw [encodeUnaryNat_def, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

lemma getD_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeUnaryNat k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

lemma falseBefore_encodeUnaryNat_append_le (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : falseBefore (encodeUnaryNat k ++ rest) p = 0 := by
  rw [falseBefore_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [getD_encodeUnaryNat_append_lt k rest hqk]
  simp

lemma falseBefore_encodeUnaryNat_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    falseBefore (encodeUnaryNat k ++ rest) (k + 1 + q) = falseBefore rest q + 1 := by
  rw [falseBefore_def, list_range_add_PL45 (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length =
      0 := falseBefore_encodeUnaryNat_append_le k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, getD_encodeUnaryNat_append_eq]
    simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((encodeUnaryNat k ++ rest).getD i false)).length = falseBefore rest q := by
    rw [List.filter_map, List.length_map, falseBefore_def]
    congr 1; refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [getD_encodeUnaryNat_append_add]
  omega

theorem nthUnaryToken_encodeUnaryNat_append (k : ℕ) (rest : List Bool) (r : ℕ) :
    nthUnaryToken (encodeUnaryNat k ++ rest) r =
      match r with | 0 => k | r' + 1 => nthUnaryToken rest r' := by
  rw [nthUnaryToken_def, List.length_append, length_encodeUnaryNat, list_range_add_PL45 (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
      decide (falseBefore (encodeUnaryNat k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, getD_encodeUnaryNat_append_eq]
    simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [getD_encodeUnaryNat_append_lt k rest hpk,
        falseBefore_encodeUnaryNat_append_le k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [falseBefore_encodeUnaryNat_append_add]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (encodeUnaryNat k ++ rest).getD p false &&
        decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hpk : p < k := List.mem_range.mp hp
      simp [falseBefore_encodeUnaryNat_append_le k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (encodeUnaryNat k ++ rest).getD p false &&
          decide (falseBefore (encodeUnaryNat k ++ rest) p = r' + 1)).length =
        nthUnaryToken rest r' := by
      rw [List.filter_map, List.length_map, nthUnaryToken_def]
      congr 1; refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [getD_encodeUnaryNat_append_add, falseBefore_encodeUnaryNat_append_add]
      simp
    dsimp only; omega

@[simp] theorem nthUnaryToken_flatMap_encodeUnaryNat (ts : List ℕ) (r : ℕ) :
    nthUnaryToken (ts.flatMap encodeUnaryNat) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [nthUnaryToken]
  | cons k ts ih =>
    rw [List.flatMap_cons, nthUnaryToken_encodeUnaryNat_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

theorem computableInPolyTime_falseBefore :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ falseBefore p.1 p.2) :=
  psnd_PL45.count_lt (pgetD_PL45 (pfst_PL45.comp pfst_PL45) psnd_PL45).not

theorem computableInPolyTime_nthUnaryToken :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst_PL45.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hL : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst_PL45.comp pfst_PL45
  have hr : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := pfst_PL45.comp psnd_PL45
  have hfb : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : (List Bool × ℕ) × ℕ ↦ falseBefore q.1.1 q.2) :=
    (hL.prodMk psnd_PL45).comp computableInPolyTime_falseBefore
  exact hbound.count_lt ((pgetD_PL45 hL psnd_PL45).and (peq_PL45 hfb hr))

/-- Encoding a unary natural number `k ↦ encodeUnaryNat k = 1^k 0` is in `ComputableInPolyTime`. -/
theorem computableInPolyTime_encodeUnaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeUnaryNat :=
  papp_PL45 (((computableInPolyTime_id unaryUnit).prodMk (pconst_PL45 true)).comp
    computableInPolyTime_list_replicate) (pconst_PL45 [false])

end Computability

end

end PLM45

section PLM46

section

namespace Computability

/-- A literal `(v, pol)` over `n` Boolean variables indexed by `Fin n`. -/
abbrev ThreeSATLiteral (n : ℕ) : Type := Fin n × Bool

/-- A disjunctive 3-SAT clause consisting of three literals over `Fin n`. -/
abbrev ThreeSATClause (n : ℕ) : Type := ThreeSATLiteral n × ThreeSATLiteral n × ThreeSATLiteral n

namespace ThreeSATClause

/-- Satisfaction of a 3-SAT clause `c` under truth assignment `τ : Fin n → Bool`. -/
def Satisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

@[simp] lemma satisfies_iff {n : ℕ} {c : ThreeSATClause n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

instance instDecidableSatisfies {n : ℕ} (c : ThreeSATClause n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))

end ThreeSATClause

/-- A canonical instance of 3-SAT: a variable count `numVars` and a list of 3-literal clauses. -/
structure ThreeSATInstance where
  /-- The number of Boolean variables in the instance. -/
  numVars : ℕ
  /-- The list of 3-literal clauses over `Fin numVars`. -/
  clauses : List (ThreeSATClause numVars)
  deriving DecidableEq

theorem ThreeSATInstance.ext {Φ₁ Φ₂ : ThreeSATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace ThreeSATInstance

/-- Satisfiability of a `ThreeSATInstance`. -/
def IsSatisfiable (Φ : ThreeSATInstance) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ

@[simp] lemma isSatisfiable_iff {Φ : ThreeSATInstance} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ := Iff.rfl

instance instDecidableIsSatisfiable (Φ : ThreeSATInstance) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ))

end ThreeSATInstance

/-- The canonical 3-SAT decision language over `ThreeSATInstance`. -/
def threeSATLanguage : Set ThreeSATInstance := {Φ | Φ.IsSatisfiable}

@[simp] lemma mem_threeSATLanguage_iff {Φ : ThreeSATInstance} :
    Φ ∈ threeSATLanguage ↔ Φ.IsSatisfiable := Iff.rfl

/-- Canonical prefix-free bit-string encoding of `Φ : ThreeSATInstance`: `numVars` in unary
(`1^k 0`) followed by six unary tokens per clause (variable index and `0`/`1` polarity bit). -/
def encodeThreeSAT (Φ : ThreeSATInstance) : List Bool :=
  encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
    encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
    encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0)

lemma encodeThreeSAT_def (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = encodeUnaryNat Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0) := rfl

def clauseRow {n : ℕ} (c : ThreeSATClause n) : List ℕ :=
  [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]

def threeSATTokens (Φ : ThreeSATInstance) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap clauseRow

lemma encodeThreeSAT_eq_flatMap_tokens (Φ : ThreeSATInstance) :
    encodeThreeSAT Φ = (threeSATTokens Φ).flatMap encodeUnaryNat := by
  rw [encodeThreeSAT_def, threeSATTokens, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [clauseRow, List.append_assoc]

lemma filterMap_false_flatMap_encodeUnaryNat_PL46 (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit ts.length := by
  induction ts with
  | nil => simp [unaryUnit_zero]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep,
      ih, List.length_cons, unaryUnit_succ]; rfl

lemma filterMap_false_encodeThreeSAT (Φ : ThreeSATInstance) :
    (encodeThreeSAT Φ).filterMap (fun b ↦ if b then none else some ()) =
      unaryUnit (1 + 6 * Φ.clauses.length) := by
  rw [encodeThreeSAT_eq_flatMap_tokens, filterMap_false_flatMap_encodeUnaryNat_PL46]
  congr 1; simp [threeSATTokens, clauseRow, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

lemma flatMap_six_getD {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

lemma nthUnaryToken_encodeThreeSAT (Φ : ThreeSATInstance) (r : ℕ) :
    nthUnaryToken (encodeThreeSAT Φ) r = (threeSATTokens Φ).getD r 0 := by
  rw [encodeThreeSAT_eq_flatMap_tokens, nthUnaryToken_flatMap_encodeUnaryNat]

lemma decide_cond_one_zero (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

lemma clauseToken_eq_map_getD (Φ : ThreeSATInstance) (j r : ℕ) (hr : r < 6) :
    nthUnaryToken (encodeThreeSAT Φ) (6 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, nthUnaryToken_encodeThreeSAT,
    threeSATTokens, List.getD_cons_succ, flatMap_six_getD _ (fun _ ↦ rfl) Φ.clauses j r hr]

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma pfst_PL46 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

lemma psnd_PL46 [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

lemma pconst_PL46 [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

lemma padd_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

lemma pmul_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

lemma psub_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

lemma pdiv_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

lemma peq_PL46 {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

lemma papp_PL46 {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

end LocalCombinators

theorem threeSAT_encode_id :
    ComputableInPolyTime encodeThreeSAT (id : List Bool → List Bool) encodeThreeSAT :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `Φ.numVars` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numVars_threeSAT :
    ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((threeSAT_encode_id.prodMk (pconst_PL46 0)).comp computableInPolyTime_nthUnaryToken).of_eq
    fun Φ ↦ nthUnaryToken_encodeThreeSAT Φ 0

/-- Extracting `Φ.clauses.length` (in unary) is computable in polynomial time. -/
theorem computableInPolyTime_numClauses_threeSAT :
    ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ Φ.clauses.length) := by
  have htok : ComputableInPolyTime encodeThreeSAT unaryUnit (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).reencode
      fun Φ ↦ (filterMap_false_encodeThreeSAT Φ).symm
  exact (pdiv_PL46 (psub_PL46 htok (pconst_PL46 1)) (pconst_PL46 6)).of_eq fun _ ↦ by omega

lemma computableInPolyTime_clauseToken_threeSAT (off : ℕ) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ nthUnaryToken (encodeThreeSAT p.1) (6 * p.2 + off)) :=
  ((pfst_PL46.comp threeSAT_encode_id).prodMk
    (padd_PL46 (pmul_PL46 (pconst_PL46 6) psnd_PL46) (pconst_PL46 off))).comp computableInPolyTime_nthUnaryToken

/-- Variable index of the first literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit1Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.1).getD 0

/-- Polarity bit of the first literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit1Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false

/-- Variable index of the second literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit2Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.1.1).getD 0

/-- Polarity bit of the second literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit2Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

/-- Variable index of the third literal of clause `j` in `Φ` (`0` if `j` is out of bounds). -/
def clauseLit3Var (Φ : ThreeSATInstance) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.2.1.1).getD 0

/-- Polarity bit of the third literal of clause `j` in `Φ` (`false` if `j` is out of bounds). -/
def clauseLit3Pol (Φ : ThreeSATInstance) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma clauseLit1Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit1Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma clauseLit2Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit2Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma clauseLit3Pol_def (Φ : ThreeSATInstance) (j : ℕ) :
    clauseLit3Pol Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp] lemma clauseLit1Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit1Var Φ j = (Φ.clauses[j]'hj).1.1.val := by
  simp [clauseLit1Var, List.getElem?_eq_getElem hj]

@[simp] lemma clauseLit1Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit1Pol Φ j = (Φ.clauses[j]'hj).1.2 := by
  simp [clauseLit1Pol, List.getElem?_eq_getElem hj]

@[simp] lemma clauseLit2Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit2Var Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
  simp [clauseLit2Var, List.getElem?_eq_getElem hj]

@[simp] lemma clauseLit2Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit2Pol Φ j = (Φ.clauses[j]'hj).2.1.2 := by
  simp [clauseLit2Pol, List.getElem?_eq_getElem hj]

@[simp] lemma clauseLit3Var_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit3Var Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
  simp [clauseLit3Var, List.getElem?_eq_getElem hj]

@[simp] lemma clauseLit3Pol_of_lt {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) : clauseLit3Pol Φ j = (Φ.clauses[j]'hj).2.2.2 := by
  simp [clauseLit3Pol, List.getElem?_eq_getElem hj]

lemma poly_clauseVar (r : ℕ) (hr : r < 6) (f : ThreeSATInstance → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ f p.1 p.2) :=
  (computableInPolyTime_clauseToken_threeSAT (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, clauseToken_eq_map_getD Φ j r hr]

lemma poly_clausePol (r : ℕ) (hr : r < 6) (f : ThreeSATInstance → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (clauseRow c).getD r 0).getD 0 = 1)) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (peq_PL46 (computableInPolyTime_clauseToken_threeSAT (r + 1)) (pconst_PL46 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, clauseToken_eq_map_getD Φ j r hr]

/-- Extracting `clauseLit1Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit1Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit1Var p.1 p.2) := poly_clauseVar 0 (by omega) clauseLit1Var fun _ _ ↦ rfl

/-- Extracting `clauseLit1Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit1Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit1Pol p.1 p.2) := poly_clausePol 1 (by omega) clauseLit1Pol fun Φ j ↦ by
  rw [clauseLit1Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `clauseLit2Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit2Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit2Var p.1 p.2) := poly_clauseVar 2 (by omega) clauseLit2Var fun _ _ ↦ rfl

/-- Extracting `clauseLit2Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit2Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit2Pol p.1 p.2) := poly_clausePol 3 (by omega) clauseLit2Pol fun Φ j ↦ by
  rw [clauseLit2Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

/-- Extracting `clauseLit3Var` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit3Var :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) unaryUnit
      (fun p ↦ clauseLit3Var p.1 p.2) := poly_clauseVar 4 (by omega) clauseLit3Var fun _ _ ↦ rfl

/-- Extracting `clauseLit3Pol` is computable in polynomial time. -/
theorem computableInPolyTime_clauseLit3Pol :
    ComputableInPolyTime (encodeProdList encodeThreeSAT unaryUnit) encodeBool
      (fun p ↦ clauseLit3Pol p.1 p.2) := poly_clausePol 5 (by omega) clauseLit3Pol fun Φ j ↦ by
  rw [clauseLit3Pol_def]; cases Φ.clauses[j]? <;> [rfl; exact (decide_cond_one_zero _).symm]

abbrev GadgetLit (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

abbrev GadgetClause (M : ℕ) : Type := GadgetLit M × GadgetLit M × GadgetLit M

def evalGadgetLit {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : GadgetLit M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

@[simp] lemma evalGadgetLit_inl {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : evalGadgetLit w aux (.inl i, p) = (w i == p) := rfl

@[simp] lemma evalGadgetLit_inr {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : evalGadgetLit w aux (.inr a, p) = (aux a == p) := rfl

def evalRawClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (GadgetLit M)) : Bool := ls.any (evalGadgetLit w aux)

def evalGadgetClause {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : GadgetClause M) : Bool :=
  evalGadgetLit w aux c.1 || evalGadgetLit w aux c.2.1 || evalGadgetLit w aux c.2.2

def litAuxLt {M : ℕ} (k : ℕ) (l : GadgetLit M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

@[simp] lemma litAuxLt_inl {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    litAuxLt (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp] lemma litAuxLt_inr {M : ℕ} (k a : ℕ) (p : Bool) :
    litAuxLt (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

def clauseAuxLt {M : ℕ} (k : ℕ) (c : GadgetClause M) : Prop :=
  litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2

@[simp] lemma clauseAuxLt_iff {M : ℕ} {k : ℕ} {c : GadgetClause M} :
    clauseAuxLt k c ↔ litAuxLt k c.1 ∧ litAuxLt k c.2.1 ∧ litAuxLt k c.2.2 := Iff.rfl

lemma litAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : GadgetLit M}
    (hl : litAuxLt k₁ l) : litAuxLt k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

lemma clauseAuxLt_mono {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : GadgetClause M}
    (hc : clauseAuxLt k₁ c) : clauseAuxLt k₂ c :=
  ⟨litAuxLt_mono h hc.1, litAuxLt_mono h hc.2.1, litAuxLt_mono h hc.2.2⟩

lemma evalGadgetLit_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : GadgetLit M} (hl : litAuxLt k l) :
    evalGadgetLit w a₁ l = evalGadgetLit w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [evalGadgetLit, h a hl]]

lemma evalGadgetClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : GadgetClause M} (hc : clauseAuxLt k c) :
    evalGadgetClause w a₁ c = evalGadgetClause w a₂ c := by
  simp only [evalGadgetClause, evalGadgetLit_congr h hc.1, evalGadgetLit_congr h hc.2.1,
    evalGadgetLit_congr h hc.2.2]

lemma evalRawClause_congr {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (GadgetLit M)} (hls : ∀ l ∈ ls, litAuxLt k l) :
    evalRawClause w a₁ ls = evalRawClause w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalRawClause, List.any_cons, evalGadgetLit_congr h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

def splitRawClause {M : ℕ} (ls : List (GadgetLit M)) (nxt : ℕ) : List (GadgetClause M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := splitRawClause ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

lemma splitSingle_spec {M : ℕ} {ls : List (GadgetLit M)} {c₀ : GadgetClause M} {nxt : ℕ}
    (hc₀ : clauseAuxLt nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      evalGadgetClause w aux c₀ = evalRawClause w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], clauseAuxLt nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (List.mem_cons_self ..); rwa [evalGadgetClause_congr hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩

lemma splitRawClause_spec {M : ℕ} :
    ∀ (ls : List (GadgetLit M)) (nxt : ℕ), (∀ l ∈ ls, litAuxLt nxt l) →
      nxt ≤ (splitRawClause ls nxt).2 ∧
      (∀ c ∈ (splitRawClause ls nxt).1, clauseAuxLt (splitRawClause ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawClause ls nxt).1, evalGadgetClause w aux' c = true) ↔
        evalRawClause w aux ls = true
  | [], nxt, _ => by
    rw [splitRawClause]; dsimp only; have hs := Nat.lt_succ_self nxt
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [evalRawClause] at h⟩⟩
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [evalGadgetClause, evalGadgetLit, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [splitRawClause]; have h := hl l (by simp)
    exact splitSingle_spec ⟨h, h, h⟩ fun _ _ ↦ by simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [splitRawClause]
    exact splitSingle_spec ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [evalGadgetClause, evalRawClause, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, litAuxLt (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        litAuxLt_mono (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      splitRawClause_spec ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : clauseAuxLt (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨litAuxLt_mono (Nat.le_succ nxt) h1, litAuxLt_mono (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, litAuxLt nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [splitRawClause]; dsimp only
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ clauseAuxLt_mono hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (List.mem_cons_self ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
      rw [evalRawClause, List.any_cons] at htl
      rw [evalRawClause, List.any_cons, List.any_cons,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h1,
        evalGadgetLit_congr (fun j hj ↦ (hpre j hj).symm) h2, ← evalRawClause,
        ← evalRawClause_congr (w := w) hpre htl_lt]
      change (evalGadgetLit w aux' l₁ || evalGadgetLit w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || evalRawClause w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : evalGadgetLit w aux' l₁
        · cases h2' : evalGadgetLit w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : evalRawClause w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(evalGadgetLit w aux l₁ || evalGadgetLit w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : evalRawClause w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [evalRawClause, List.any_cons, ← evalRawClause,
          evalRawClause_congr (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || evalRawClause w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]
        rw [evalRawClause, List.any_cons, List.any_cons, ← evalRawClause] at hev; dsimp only [y]
        cases h1v : evalGadgetLit w aux l₁
        · cases h2v : evalGadgetLit w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases evalGadgetLit w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [evalGadgetClause_congr hpre' hfirst, evalGadgetClause,
          evalGadgetLit_congr h1pre h1, evalGadgetLit_congr h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
        cases evalGadgetLit w aux l₁ <;> cases evalGadgetLit w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

def splitRawCNF {M : ℕ} : List (List (GadgetLit M)) → ℕ → List (GadgetClause M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := splitRawClause cl nxt; let r2 := splitRawCNF cls r1.2; (r1.1 ++ r2.1, r2.2)

lemma splitRawCNF_spec {M : ℕ} (cls : List (List (GadgetLit M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, litAuxLt nxt l) →
      nxt ≤ (splitRawCNF cls nxt).2 ∧
      (∀ c ∈ (splitRawCNF cls nxt).1, clauseAuxLt (splitRawCNF cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (splitRawCNF cls nxt).1, evalGadgetClause w aux' c = true) ↔
        ∀ cl ∈ cls, evalRawClause w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := splitRawClause_spec cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (splitRawClause cl nxt).2 fun c hc l hl ↦
      litAuxLt_mono hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
      (fun h ↦ clauseAuxLt_mono hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
        rwa [evalRawClause_congr hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [evalRawClause_congr hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [evalGadgetClause_congr hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

def allAssignments : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (allAssignments M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

lemma mem_allAssignments : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ allAssignments M
  | 0, w => by simp [allAssignments, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [allAssignments, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, mem_allAssignments (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

/-- Compiles an `M`-ary Boolean relation `R : (Fin M → Bool) → Bool` into an equisatisfiable finite
3-CNF gadget `(clauses, numAux)` via truth-table falsifying clauses and Tseitin splitting. -/
def compileBoolRel {M : ℕ} (R : (Fin M → Bool) → Bool) : List (GadgetClause M) × ℕ :=
  splitRawCNF ((allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

/-- Correctness of `compileBoolRel`: all auxiliary indices in `(compileBoolRel R).1` are `<`
`(compileBoolRel R).2`, and `R w = true` iff some auxiliary assignment satisfies every clause. -/
theorem compileBoolRel_spec {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (compileBoolRel R).1, clauseAuxLt (compileBoolRel R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (compileBoolRel R).1, evalGadgetClause w aux c = true := by
  let raw : List (List (GadgetLit M)) := (allAssignments M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : compileBoolRel R = splitRawCNF raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, litAuxLt 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := Option.some.inj ha; subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := splitRawCNF_spec raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (splitRawCNF raw 0).1, evalGadgetClause w aux c = true) ↔
      ∀ cl ∈ raw, evalRawClause w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := Option.some.inj ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      List.mem_filterMap.mpr ⟨w, mem_allAssignments w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

def instantiateGadgetLit {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : GadgetLit M) (hl : litAuxLt k l) :
    ThreeSATLiteral N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

def instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (ThreeSATClause N) :=
  cs.pmap (fun c hc ↦ (instantiateGadgetLit wires hw auxBase k hk c.1 hc.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.1 hc.2.1,
    instantiateGadgetLit wires hw auxBase k hk c.2.2 hc.2.2)) hcs

def encodeGadgetLit {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : GadgetLit M) : List Bool :=
  encodeUnaryNat (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    encodeUnaryNat (cond l.2 1 0)

def encodeGadget {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ encodeGadgetLit wires auxBase c.1 ++
    encodeGadgetLit wires auxBase c.2.1 ++ encodeGadgetLit wires auxBase c.2.2

lemma encode_instantiateGadget {M N : ℕ} (cs : List (GadgetClause M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, clauseAuxLt k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((instantiateGadget cs k hcs wires hw auxBase hk).flatMap fun c ↦
      encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
      encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
      encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      encodeGadget cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, clauseAuxLt k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt k l),
        encodeUnaryNat (instantiateGadgetLit wires hw auxBase k hk l hl).1.1 ++
          encodeUnaryNat (cond (instantiateGadgetLit wires hw auxBase k hk l hl).2 1 0) =
          encodeGadgetLit wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((instantiateGadget cs k hcs' wires hw auxBase hk).flatMap _) =
      (encodeGadgetLit wires auxBase c.1 ++ encodeGadgetLit wires auxBase c.2.1 ++
        encodeGadgetLit wires auxBase c.2.2) ++ encodeGadget cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

lemma satisfies_instantiateGadget_iff {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (compileBoolRel R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ instantiateGadget (compileBoolRel R).1 (compileBoolRel R).2
        (compileBoolRel_spec R).1 wires hw auxBase hk, c.Satisfies τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((compileBoolRel_spec R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : GadgetLit M) (hl : litAuxLt (compileBoolRel R).2 l),
      τ (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).1 =
        (instantiateGadgetLit wires hw auxBase (compileBoolRel R).2 hk l hl).2 →
      evalGadgetLit (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [instantiateGadgetLit, evalGadgetLit] using heq
    · have haN : auxBase + a < N := by have : a < (compileBoolRel R).2 := hl; omega
      simpa [instantiateGadgetLit, evalGadgetLit, haN] using heq
  dsimp only [evalGadgetClause]
  rcases ThreeSATClause.satisfies_iff.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

/-- Specification of a Boolean constraint `(M, R, wires)` over `N₀` shared base variables. -/
abbrev GSpec (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

lemma slot_aux_bound {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (Nat.add_le_add_left hk (s * B))
    ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
  omega

lemma mem_and_lt_of_mem_zipIdx {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

def instSlot {N₀ : ℕ} (B len : ℕ) (g : GSpec N₀) (s : ℕ)
    (hb : (compileBoolRel g.2.1).2 ≤ B) (hs : s < len) : List (ThreeSATClause (N₀ + len * B)) :=
  instantiateGadget (compileBoolRel g.2.1).1 (compileBoolRel g.2.1).2
    (compileBoolRel_spec g.2.1).1 (fun i ↦ (g.2.2 i).1)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B) (slot_aux_bound hb hs)

/-- Instantiates a list of Boolean constraint gadgets `gs` over `N₀` base variables into a single
`ThreeSATInstance` with `N₀ + gs.length * B` variables. -/
def instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) : ThreeSATInstance :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)).flatten⟩

theorem encode_instGadgetList {N₀ : ℕ} (B : ℕ) (gs : List (GSpec N₀))
    (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    encodeThreeSAT (instGadgetList B gs hB) = encodeUnaryNat (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)) := by
  rw [encodeThreeSAT_def]; dsimp only [instGadgetList]; congr 1
  have haux : ∀ (L : List (GSpec N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        instSlot B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        encodeUnaryNat c.1.1.1 ++ encodeUnaryNat (cond c.1.2 1 0) ++
        encodeUnaryNat c.2.1.1.1 ++ encodeUnaryNat (cond c.2.1.2 1 0) ++
        encodeUnaryNat c.2.2.1.1 ++ encodeUnaryNat (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        encodeGadget (compileBoolRel p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [instSlot, encode_instantiateGadget, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ mem_and_lt_of_mem_zipIdx hm)

/-- Equisatisfiability of `instGadgetList` whenever `B` bounds every gadget's auxiliary count. -/
theorem instGadgetList_isSatisfiable_iff {N₀ : ℕ} (B : ℕ)
    (gs : List (GSpec N₀)) (hB : ∀ g ∈ gs, (compileBoolRel g.2.1).2 ≤ B) :
    (instGadgetList B gs hB).IsSatisfiable ↔
      ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  rw [ThreeSATInstance.isSatisfiable_iff]; dsimp only [instGadgetList]; constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ τ ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_add_right _ _)⟩, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
    exact satisfies_instantiateGadget_iff (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B)
      (slot_aux_bound (hB gs[s] (List.getElem_mem hs)) hs) τ
      fun c hc ↦ hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
  · rintro ⟨base, hbase⟩; classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((compileBoolRel_spec (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (List.getElem_mem hs))
    let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
      else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.1 < N₀ then base ⟨v.1, hv⟩ else slotAux ((v.1 - N₀) / B) ((v.1 - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
    rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (mem_and_lt_of_mem_zipIdx hzip).2
    have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
    have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget); subst hgs
    rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (compileBoolRel_spec (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (List.getElem_mem hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := instantiateGadgetLit (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _))
      (N₀ + s * B) (compileBoolRel (gs[s]).2.1).2 (slot_aux_bound hB_s hs)
    have hlit : ∀ (l : GadgetLit (gs[s]).1) (hl : litAuxLt (compileBoolRel (gs[s]).2.1).2 l),
        evalGadgetLit (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · dsimp only [litInst, instantiateGadgetLit, τ]
        simp only [((gs[s]).2.2 i).2, ↓reduceDIte, Fin.eta]; simpa [evalGadgetLit] using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
        dsimp only [litInst, instantiateGadgetLit, τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
          show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
        simpa [evalGadgetLit] using hev
    rw [ThreeSATClause.satisfies_iff]
    dsimp only [evalGadgetClause] at hspec; simp only [Bool.or_eq_true] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

lemma computableInPolyTime_encodeGadgetLit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) (l : GadgetLit M) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadgetLit (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : ComputableInPolyTime ea unaryUnit
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact padd_PL46 ha (pconst_PL46 a)]
  exact papp_PL46 (hv.comp computableInPolyTime_encodeUnaryNat)
    (pconst_PL46 (encodeUnaryNat (cond l.2 1 0)))

theorem computableInPolyTime_encodeGadget {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (GadgetClause M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, ComputableInPolyTime ea unaryUnit (wires i))
    (ha : ComputableInPolyTime ea unaryUnit auxBase) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeGadget cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := computableInPolyTime_encodeGadgetLit wires auxBase hw ha
  induction cs with
  | nil => exact pconst_PL46 []
  | cons c cs ih =>
    exact (papp_PL46 (papp_PL46 (papp_PL46 (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [encodeGadget, List.append_assoc]

end Computability

end

end PLM46
