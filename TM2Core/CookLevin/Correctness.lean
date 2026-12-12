/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): the polynomial-time TM2 layer.

Adapted from Google DeepMind's formal-papers (PaperLib), https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Lean v4.36.0), from the PaperLib modules
Computability/Complexity/CookLevin/{Tableau, Equisatisfiability}
(the second of three files of Cook-Levin).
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
import TM2Core.CookLevin.Tableau

/-!
# Cook-Levin, part 2: the tableau is satisfiable iff some witness is accepted

`Computability.TableauParams.tableauInstance_isSatisfiable_iff`: the 3-SAT instance of a tableau is
satisfiable iff some binary witness of length at most `Q`, placed after the input, makes the micro-machine
halt within `T` steps with an accepting symbol on top of its output stack.
-/

section PLM50

section

namespace Computability

open Turing

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

lemma getElem?_microStepStk {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (microStepStk prog k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match prog pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [microStepStk_def]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases prog pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [if_pos hjS]; exact List.getElem?_eq_none (by omega)
        · rw [if_neg hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

lemma microRelWitnessBlank_comp_appendWires (base : Fin P.numBaseVars → Bool)
    (u v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelWitnessBlank P.M (base ∘ appendWires u v) =
      match decodeOptFinBits P.M.C (base ∘ u) with
      | none => decide (decodeOptFinBits P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBSym P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelWitnessBlank_def, h0, h1]; simp only
  cases decodeOptFinBits P.M.C (base ∘ u) <;> rfl

lemma microRelAccept_comp_appendWires (base : Fin P.numBaseVars → Bool)
    (u : Fin (microBCtrl P.M) → Fin P.numBaseVars)
    (v : Fin (microBSym P.M) → Fin P.numBaseVars) :
    microRelAccept P.M P.isAcceptSym (base ∘ appendWires u v) =
      match (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).1,
            (decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u)).2,
            decodeOptFinBits P.M.C (base ∘ v) with
      | none, some _, some sym => P.isAcceptSym sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ appendWires u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ comp_appendWires_left base u v i
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ appendWires u v) ⟨microBCtrl P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ comp_appendWires_right base u v i
  rw [microRelAccept_def, h0, h1]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases decodeOptFinBits P.M.C (base ∘ v) <;> rfl

lemma microRelCtrl_comp_wiresCtrlStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) :
    microRelCtrl P.M (base ∘ P.wiresCtrlStep t ht) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht))
      let hs := decodeOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht))
      let c1 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht)
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := microStepCtrl P.M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCtrlStep t ht) ⟨microBCtrl P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresHead t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresHead t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCtrlStep t ht)
        ⟨microBCtrl P.M + microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl (t + 1) ht := by
    funext i; simp only [Function.comp_apply, wiresCtrlStep_def]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.wiresCtrl (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [microRelCtrl_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
    rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

lemma microRelHead_comp_wiresHeadCheck (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    microRelHead P.M k (base ∘ P.wiresHeadCheck t ht k) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht)
      let hs := decodeOptFinBits P.M.C (base ∘ P.wiresHead t ht)
      let top := decodeOptFinBits P.M.C (base ∘ P.wiresCell t ht k 0 P.S_pos)
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match P.M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl t ht := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k) ⟨microBCtrl P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresHead t ht := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresHead t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresHeadCheck t ht k)
        ⟨microBCtrl P.M + microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t ht k 0 P.S_pos := by
    funext i; simp only [Function.comp_apply, wiresHeadCheck_def]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.wiresCell t ht k 0 P.S_pos) (Fin.ext (by dsimp only; omega))
  rw [microRelHead_def, h0, h1, h2]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

lemma microRelCell_comp_wiresCellStep (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    microRelCell P.M k (j == 0) (j + 1 == P.S) (base ∘ P.wiresCellStep t ht k j hj) =
      let c0 := decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht))
      let left := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (Nat.le_of_lt ht) k (j - 1) (by omega))
      let cur := decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht) k j hj)
      let right := decodeOptFinBits P.M.C
        (base ∘ P.wiresCell t (Nat.le_of_lt ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let next := decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht k j hj)
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match P.M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if j == 0 then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if j + 1 == P.S then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := by
  have h0 : (fun i : Fin (microBCtrl P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCtrl t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj) ⟨microBCtrl P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k j hj := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 2 * microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by omega)]
    exact congrArg (base ∘ P.wiresCell t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (microBSym P.M) ↦
      (base ∘ P.wiresCellStep t ht k j hj)
        ⟨microBCtrl P.M + 3 * microBSym P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.wiresCell (t + 1) ht k j hj := by
    funext i; simp only [Function.comp_apply, wiresCellStep_def]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega)]
    exact congrArg (base ∘ P.wiresCell (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [microRelCell_def, h0, h1, h2, h3, h4]; simp only
  rcases decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

lemma filterMap_range_getElem?_of_mono {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((List.range Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((List.range m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [List.range_succ, List.filterMap_append]
      have hs' := hm' m' (Nat.lt_succ_self m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((List.range m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [List.range_succ, List.filterMap_append]
      rcases hfm : f m with _ | bm
      · have hs := hall m (Nat.lt_succ_self m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [List.filterMap_cons_some hfm, List.filterMap_nil]
        by_cases hrm : r < m
        · rw [List.getElem?_append_left (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((List.range Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := List.mem_range.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (List.range Q) = (List.range (Q - m)).map (m + ·) := by
          have hsplit : List.range Q = List.range m ++ (List.range (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_singleton, List.append_assoc]
          rw [hsplit, List.drop_left' (List.length_range (n := m))]
        rw [hdrop] at hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (List.range Q).filterMap f = (List.range m).filterMap f := by
      rw [← List.take_append_drop m (List.range Q), List.filterMap_append, hpost_nil,
        List.append_nil, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp; omega))

lemma tableau_sound_step (base : Fin P.numBaseVars → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.stepGadgets t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t (Nat.le_of_lt ht0)) =
      (cfg.1, some cfg.2.1))
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k j hj) =
        (cfg.2.2 k)[j]?) :
    let cfg' := microStep P.M.prog cfg
    decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) = (cfg'.1, some cfg'.2.1) ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) = (cfg'.2.2 k)[j]? := by
  let hs_t := decodeOptFinBits P.M.C (base ∘ P.wiresHead t (Nat.le_of_lt ht0))
  have hctrl_sat : microRelCtrl P.M (base ∘ P.wiresCtrlStep t ht0) = true :=
    h_step ⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M, P.wiresCtrlStep t ht0⟩
      (by simp [stepGadgets_def])
  rw [P.microRelCtrl_comp_wiresCtrlStep base t ht0, hctrl_t] at hctrl_sat
  dsimp only at hctrl_sat
  have hctrl_eq : microStepCtrl P.M.prog cfg.1 cfg.2.1 hs_t =
      microStepCtrl P.M.prog cfg.1 cfg.2.1 (microReadHead P.M.prog cfg.1 cfg.2.2) := by
    rcases hcfg1 : cfg.1 with _ | pc
    · rfl
    · have hhead_pc : ∀ k : Fin P.M.nK,
          (match P.M.prog pc with
           | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs_t = (cfg.2.2 k)[0]?) else true
           | _ => true) = true := fun k ↦ by
        have hhd := h_step
          ⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
            P.wiresHeadCheck t (Nat.le_of_lt ht0) k⟩
          (by simp only [stepGadgets_def, List.cons_append, List.mem_cons, List.mem_append,
                List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
        dsimp only at hhd
        rw [P.microRelHead_comp_wiresHeadCheck base t (Nat.le_of_lt ht0) k,
          hctrl_t, hcfg1, hcell_t k 0 P.S_pos] at hhd
        exact hhd
      rw [microStepCtrl_def, microStepCtrl_def, microReadHead_def]; dsimp only
      rcases hprog : P.M.prog pc with
        ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  refine ⟨?_, fun k j hj ↦ ?_⟩
  · rcases hc1 : decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl (t + 1) ht0) with ⟨opc1, _ | v1⟩
    · rw [hc1] at hctrl_sat; cases hctrl_sat
    · rw [hc1] at hctrl_sat; dsimp only at hctrl_sat
      rcases of_decide_eq_true hctrl_sat with ⟨hopc1, hv1⟩
      rw [hctrl_eq] at hopc1 hv1
      rw [microStep_def, hopc1, hv1]
  · have hcs := h_step
      ⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j == 0) (j + 1 == P.S),
        P.wiresCellStep t ht0 k j hj⟩
      (by simp only [stepGadgets_def, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.microRelCell_comp_wiresCellStep base t ht0 k j hj, hctrl_t] at hcs
    dsimp only at hcs
    rw [microStep_def]; dsimp only
    rw [getElem?_microStepStk P.M.prog k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
    rcases hcfg1 : cfg.1 with _ | pc
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢
      rcases hprog : P.M.prog pc with
        ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hj0 : j = 0
          · simpa [hj0] using hnx
          · have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                decodeOptFinBits P.M.C
                  (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
              simpa [hj0] using hnx
            simpa [hj0] using hnx'.trans (hcell_t k (j - 1) (by omega))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hjS : j + 1 = P.S
          · simpa [hjS] using hnx
          · have hjlt : j + 1 < P.S := by omega
            have hnx' : decodeOptFinBits P.M.C (base ∘ P.wiresCell (t + 1) ht0 k j hj) =
                decodeOptFinBits P.M.C (base ∘ P.wiresCell t (Nat.le_of_lt ht0) k
                  (if j + 1 < P.S then j + 1 else j) (by rw [if_pos hjlt]; exact hjlt)) := by
              simpa [hjS] using hnx
            simpa [hjS] using hnx'.trans ((hcell_t k (if j + 1 < P.S then j + 1 else j)
              (by rw [if_pos hjlt]; exact hjlt)).trans (by simp [hjlt]))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)

lemma tableau_sound_of_base (base : Fin P.numBaseVars → Bool)
    (hg_mem : ∀ g ∈ P.tableauGadgets, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
        (some P.M.pcMain, P.M.vInit,
          fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
      let res := (microStep P.M.prog)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.isAcceptSym sym = true := by
  have h_initCtrl : microRelInitCtrl P.M (base ∘ P.wiresCtrl 0 (Nat.zero_le _)) = true :=
    hg_mem ⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩
      (by simp [tableauGadgets_def])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.initCellGadget k j.1 j.2).2.1 (base ∘ (P.initCellGadget k j.1 j.2).2.2) = true :=
    fun k j ↦ hg_mem _ (by
      simp only [tableauGadgets_def, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.witnessBlankGadget r hr).2.1 (base ∘ (P.witnessBlankGadget r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
      simp only [tableauGadgets_def, List.mem_append, List.mem_pmap]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : GSpec P.numBaseVars), g ∈ P.stepGadgets t.1 t.2 →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦
    hg_mem _ (by
      simp only [tableauGadgets_def, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : microRelAccept P.M P.isAcceptSym
      (base ∘ appendWires (P.wiresCtrl P.T le_rfl)
        (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)) = true :=
    hg_mem ⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
      appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩
      (by simp [tableauGadgets_def])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match decodeOptFinBits P.M.C
          (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (List.range P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [witnessBlankGadget_def] at hwb; dsimp only at hwb
    rw [P.microRelWitnessBlank_comp_appendWires] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dif_pos (by omega : r < P.Q)] at h0
    rw [dif_pos hr]
    rcases hcell0 : decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.inSyms.length + r < P.S),
      (w.map P.inR)[r]? =
        decodeOptFinBits P.M.C (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.inSyms.length + r) hj) := by
    intro r hr hj
    rw [List.getElem?_map, filterMap_range_getElem?_of_mono witOpt hwit_mono r hr]
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.inSyms.length + r, hj⟩
    rw [initCellGadget_def] at hwc; dsimp only at hwc
    rw [if_pos rfl, dif_neg (by omega), if_pos (by omega)] at hwc
    dsimp only at hwc; rw [microRelWitnessCell_def] at hwc
    dsimp only [witOpt]; rw [dif_pos hr]
    rcases hcell : decodeOptFinBits P.M.C
        (base ∘ P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj) with _ | c
    · rfl
    · rw [hcell] at hwc
      rcases of_decide_eq_true hwc with rfl | rfl
      · simp [P.inR_injective.ne Bool.false_ne_true]
      · simp
  let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.pcMain, P.M.vInit,
      fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      let cfg := (microStep P.M.prog)^[t] initCfg
      decodeCtrlBits P.M.nPC P.M.nσ (base ∘ P.wiresCtrl t ht) = (cfg.1, some cfg.2.1) ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        decodeOptFinBits P.M.C (base ∘ P.wiresCell t ht k j hj) = (cfg.2.2 k)[j]? := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [microRelInitCtrl_def] at h_initCtrl
      refine ⟨of_decide_eq_true h_initCtrl, fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [initCellGadget_def] at hic; dsimp only [initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [if_pos rfl] at hic ⊢
        by_cases h1 : j < P.inSyms.length
        · rw [dif_pos h1] at hic; dsimp only at hic; rw [microRelFixSym_def] at hic
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          exact of_decide_eq_true hic
        · rw [dif_neg h1] at hic
          by_cases h2 : j < P.inSyms.length + P.Q
          · rw [List.getElem?_append_right (by omega)]
            have hr : j - P.inSyms.length < P.Q := by omega
            have hjeq : P.inSyms.length + (j - P.inSyms.length) = j := by omega
            have hw' := hwit_cell (j - P.inSyms.length) hr (by omega)
            have hwires : P.wiresCell 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
                (P.inSyms.length + (j - P.inSyms.length)) (by omega) =
                P.wiresCell 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [wiresCell_def, hjeq])
            rw [hwires] at hw'
            exact hw'.symm
          · rw [if_neg h2] at hic; dsimp only at hic; rw [microRelFixSym_def] at hic
            rw [List.getElem?_eq_none (by simp; omega)]
            exact of_decide_eq_true hic
      · rw [if_neg hk] at hic ⊢; dsimp only at hic; rw [microRelFixSym_def] at hic
        simp only [List.getElem?_nil]
        exact of_decide_eq_true hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
      have hlen_t : ∀ k : Fin P.M.nK, (((microStep P.M.prog)^[t] initCfg).2.2 k).length < P.S :=
        fun k ↦ by
          have h1 := length_iterate_microStep_le P.M.prog initCfg t k
          have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
            dsimp only [initCfg]; split_ifs <;> simp; omega
          have := P.hS; omega
      simpa only [Function.iterate_succ_apply'] using
        P.tableau_sound_step base t ht (h_step ⟨t, ht⟩)
          ((microStep P.M.prog)^[t] initCfg) hlen_t hctrl_t hcell_t
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  refine ⟨w, hw_len, ?_⟩
  rw [P.microRelAccept_comp_appendWires, hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.S_pos] at h_acc
  dsimp only at h_acc ⊢
  rcases hres1 : ((microStep P.M.prog)^[P.T] initCfg).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : (((microStep P.M.prog)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      exact ⟨rfl, sym, by rwa [List.head?_eq_getElem?], h_acc⟩
  · rw [hres1] at h_acc; cases h_acc

def canonicalBaseNat
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.rowStride
  let r := u % P.rowStride
  let cfg := cfgAt t
  if hr1 : r < microBCtrl P.M then
    encodeCtrlBits P.M.nPC P.M.nσ cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < microBCtrl P.M + microBSym P.M then
    encodeOptFinBits P.M.C (microReadHead P.M.prog cfg.1 cfg.2.2)
      ⟨r - microBCtrl P.M, by rw [microBSym_def] at hr2; omega⟩
  else
    let rem := r - (microBCtrl P.M + microBSym P.M)
    let kj := rem / microBSym P.M
    let b := rem % microBSym P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      encodeOptFinBits P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?) ⟨b, Nat.mod_lt _ (bitWidth_pos _)⟩
    else false

def canonicalBase
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (u : Fin P.numBaseVars) : Bool :=
  P.canonicalBaseNat cfgAt u.1

lemma rowStride_pos : 0 < P.rowStride := by
  have := bitWidth_pos (P.M.C + 1)
  rw [rowStride_def, microBSym_def]
  omega

lemma canonicalBase_wiresCtrl
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.canonicalBase cfgAt ∘ P.wiresCtrl t ht =
      encodeCtrlBits P.M.nPC P.M.nσ (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.1 < P.rowStride := by have := i.2; rw [rowStride_def]; omega
  change P.canonicalBaseNat cfgAt (t * P.rowStride + i.1) = _
  dsimp only [canonicalBaseNat]
  have hdiv : (t * P.rowStride + i.1) / P.rowStride = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.rowStride_pos, Nat.div_eq_of_lt hi_rs, Nat.add_zero]
  have hmod : (t * P.rowStride + i.1) % P.rowStride = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, i.2, ↓reduceDIte]

lemma canonicalBase_wiresHead
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.canonicalBase cfgAt ∘ P.wiresHead t ht =
      encodeOptFinBits P.M.C (microReadHead P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : microBCtrl P.M + i.1 < P.rowStride := by have := i.2; rw [rowStride_def]; omega
  change P.canonicalBaseNat cfgAt (t * P.rowStride + microBCtrl P.M + i.1) = _
  dsimp only [canonicalBaseNat]
  have hdiv : (t * P.rowStride + microBCtrl P.M + i.1) / P.rowStride = t := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.rowStride_pos, Nat.div_eq_of_lt hi_rs,
      Nat.add_zero]
  have hmod : (t * P.rowStride + microBCtrl P.M + i.1) % P.rowStride = microBCtrl P.M + i.1 := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, show ¬ (microBCtrl P.M + i.1 < microBCtrl P.M) by omega,
    Nat.add_lt_add_left i.2 (microBCtrl P.M), ↓reduceDIte]
  exact congrArg (encodeOptFinBits P.M.C _) (Fin.ext (by simp))

lemma canonicalBase_wiresCell
    (cfgAt : ℕ → MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.canonicalBase cfgAt ∘ P.wiresCell t ht k j hj =
      encodeOptFinBits P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.1 * P.S + j < P.M.nK * P.S := by
    calc k.1 * P.S + j < k.1 * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k.1 + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.2
  have hkjb : (k.1 * P.S + j) * microBSym P.M + i.1 < P.M.nK * P.S * microBSym P.M := by
    calc (k.1 * P.S + j) * microBSym P.M + i.1
        < (k.1 * P.S + j) * microBSym P.M + microBSym P.M := Nat.add_lt_add_left i.2 _
      _ = (k.1 * P.S + j + 1) * microBSym P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * microBSym P.M := Nat.mul_le_mul_right _ hkj
  let off := microBCtrl P.M + microBSym P.M + ((k.1 * P.S + j) * microBSym P.M + i.1)
  have hoff_rs : off < P.rowStride := by dsimp only [off]; rw [rowStride_def]; omega
  change P.canonicalBaseNat cfgAt
    (t * P.rowStride + microBCtrl P.M + microBSym P.M + (k.1 * P.S + j) * microBSym P.M + i.1) = _
  have hval : t * P.rowStride + microBCtrl P.M + microBSym P.M +
      (k.1 * P.S + j) * microBSym P.M + i.1 = t * P.rowStride + off := by dsimp only [off]; omega
  rw [hval]
  dsimp only [canonicalBaseNat]
  have hdiv : (t * P.rowStride + off) / P.rowStride = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.rowStride_pos, Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
  have hmod : (t * P.rowStride + off) % P.rowStride = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
  have hrem : off - (microBCtrl P.M + microBSym P.M) = (k.1 * P.S + j) * microBSym P.M + i.1 := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < microBSym P.M := bitWidth_pos _
  have hdiv1 : ((k.1 * P.S + j) * microBSym P.M + i.1) / microBSym P.M = k.1 * P.S + j := by
    rw [Nat.mul_comm _ (microBSym P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.2,
      Nat.add_zero]
  have hmod1 : ((k.1 * P.S + j) * microBSym P.M + i.1) % microBSym P.M = i.1 := by
    rw [Nat.mul_comm _ (microBSym P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have hdiv2 : (k.1 * P.S + j) / P.S = k.1 := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_div P.S_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod2 : (k.1 * P.S + j) % P.S = j := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hk_eq : (⟨k.1, k.2⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < microBCtrl P.M) by dsimp only [off]; omega,
    show ¬ (off < microBCtrl P.M + microBSym P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.2, hk_eq]

lemma tableau_complete_step (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : GSpec P.numBaseVars) (hg : g ∈ P.stepGadgets t.1 t.2) :
    let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
      (some P.M.pcMain, P.M.vInit,
        fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (microStep P.M.prog)^[s] initCfg
    g.2.1 (P.canonicalBase cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [stepGadgets_def, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.microRelCtrl_comp_wiresCtrlStep, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresHead,
      P.canonicalBase_wiresCtrl, decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits,
      decodeCtrlBits_encodeCtrlBits]
    have hstep : cfgAt (t.1 + 1) = microStep P.M.prog (cfgAt t.1) :=
      Function.iterate_succ_apply' _ t.1 initCfg
    rw [hstep, microStep_def]; simp
  · dsimp only
    rw [P.microRelHead_comp_wiresHeadCheck, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresHead,
      P.canonicalBase_wiresCell, decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits, microReadHead_def]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · rfl
    · dsimp only
      rcases P.M.prog pc with ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  · dsimp only
    rw [P.microRelCell_comp_wiresCellStep, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresCell,
      P.canonicalBase_wiresCell, P.canonicalBase_wiresCell, P.canonicalBase_wiresCell,
      decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits]
    have hlen_t : ((cfgAt t.1).2.2 k).length < P.S := by
      dsimp only [cfgAt]
      have h1 := length_iterate_microStep_le P.M.prog initCfg t.1 k
      have h0 : (initCfg.2.2 k).length ≤ P.inSyms.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.2; omega
    have hstep : (cfgAt (t.1 + 1)).2.2 k =
        microStepStk P.M.prog k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k) := by
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply', microStep_def]
    rw [hstep, getElem?_microStepStk P.M.prog k (cfgAt t.1).1 (cfgAt t.1).2.1
      ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · simp
    · dsimp only
      rcases P.M.prog pc with ⟨k', _, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · by_cases hk' : k' = k <;> by_cases hj0 : j.1 = 0 <;> simp [hk', hj0]
      · simp
      · by_cases hk' : k' = k
        · by_cases hjS : j.1 + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.1 + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

/-- Fundamental equisatisfiability of the Cook–Levin tableau: `P.tableauInstance` is satisfiable
if and only if there exists a binary witness `w : List Bool` of length `≤ P.Q` such that running
`P.M.prog` for `P.T` micro-steps from `(P.inSyms ++ w.map P.inR)` on stack `k₀` halts with top
symbol of stack `k₁` satisfying `P.isAcceptSym`. -/
theorem tableauInstance_isSatisfiable_iff :
    P.tableauInstance.IsSatisfiable ↔
      ∃ w : List Bool, w.length ≤ P.Q ∧
        let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
          (some P.M.pcMain, P.M.vInit,
            fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
        let res := (microStep P.M.prog)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.isAcceptSym sym = true := by
  rw [tableauInstance_def, instGadgetList_isSatisfiable_iff]
  refine ⟨fun ⟨base, hbase⟩ ↦ P.tableau_sound_of_base base hbase, ?_⟩
  rintro ⟨w, hw_len, hpc_T, sym, hhead_T, hacc_sym⟩
  let initCfg : MicroCfg (Fin P.M.nK) (Fin P.M.nPC) (Fin P.M.nσ) (Fin P.M.C) :=
    (some P.M.pcMain, P.M.vInit,
      fun k ↦ if k = P.M.eK tm.k₀ then P.inSyms ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (microStep P.M.prog)^[t] initCfg
  refine ⟨P.canonicalBase cfgAt, fun g hg ↦ ?_⟩
  simp only [tableauGadgets_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · dsimp only; rw [microRelInitCtrl_def]
    rw [P.canonicalBase_wiresCtrl cfgAt 0 (Nat.zero_le _), decodeCtrlBits_encodeCtrlBits]
    simp [cfgAt, initCfg]
  · rw [initCellGadget_def]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      have hstk0 : (cfgAt 0).2.2 k = P.inSyms ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.1 < P.inSyms.length
      · rw [dif_pos hj_in]; dsimp only; rw [microRelFixSym_def]
        rw [P.canonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.1 j.2,
          decodeOptFinBits_encodeOptFinBits, hstk0,
          List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
        simp
      · rw [dif_neg hj_in]
        by_cases hj_w : j.1 < P.inSyms.length + P.Q
        · rw [if_pos hj_w]; dsimp only; rw [microRelWitnessCell_def]
          rw [P.canonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            decodeOptFinBits_encodeOptFinBits, hstk0,
            List.getElem?_append_right (by omega), List.getElem?_map]
          rcases w[j.1 - P.inSyms.length]? with _ | (_ | _) <;> simp
        · rw [if_neg hj_w]; dsimp only; rw [microRelFixSym_def]
          rw [P.canonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            decodeOptFinBits_encodeOptFinBits, hstk0, List.getElem?_eq_none (by simp; omega)]
          simp
    · rw [if_neg hk]; dsimp only; rw [microRelFixSym_def]
      rw [P.canonicalBase_wiresCell cfgAt 0 (Nat.zero_le _) k j.1 j.2,
        decodeOptFinBits_encodeOptFinBits]
      simp [cfgAt, initCfg, hk]
  · rw [witnessBlankGadget_def]; dsimp only
    rw [P.microRelWitnessBlank_comp_appendWires, P.canonicalBase_wiresCell,
      P.canonicalBase_wiresCell, decodeOptFinBits_encodeOptFinBits,
      decodeOptFinBits_encodeOptFinBits]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.inSyms ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.inSyms ++ w.map P.inR)[P.inSyms.length + r.1]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.inSyms ++ w.map P.inR)[P.inSyms.length + (r.1 + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.tableau_complete_step w hw_len t g hg
  · dsimp only
    rw [P.microRelAccept_comp_appendWires, P.canonicalBase_wiresCtrl, P.canonicalBase_wiresCell,
      decodeCtrlBits_encodeCtrlBits, decodeOptFinBits_encodeOptFinBits]
    rw [List.head?_eq_getElem?] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym

end TableauParams

end Computability

end

end PLM50
