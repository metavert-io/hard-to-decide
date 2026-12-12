/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): the polynomial-time TM2 layer.

Adapted from Google DeepMind's formal-papers (PaperLib), https://github.com/google-deepmind/formal-papers,
commit e40841e338ca701766205118b02a9f4339ceef94 (Lean v4.36.0), from the PaperLib modules
Computability/Complexity/CookLevin/{MicroMachine, Tableau}
(the first of three files of Cook-Levin).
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
import TM2Core.ThreeSAT

/-!
# Cook-Levin, part 1: micro-machines and the tableau

A `Turing.FinTM2` is compiled into a uniform micro-machine with one alphabet and one stack operation per
step (`Computability.MicroOp`, `Computability.MicroCompiled`, `Computability.compileFinTM2`). A run of `T`
micro-steps on stacks of depth `S` is described by Boolean variables, one row per step
(`Computability.TableauParams`), and the constraints between rows are Boolean gadgets
(`TableauParams.tableauGadgets`) compiled into one 3-SAT instance, `TableauParams.tableauInstance`.
Part 2 (`TM2Core.CookLevin.Correctness`) proves that instance equisatisfiable with an accepting run; part 3
(`TM2Core.CookLevin.Reduction`) computes it in polynomial time.
-/

section PLM48

section

namespace Computability

open Turing StateTransition

/-- Atomic single-stack micro-instruction of a uniform finite-stack machine. -/
inductive MicroOp (K PC σ Sym : Type) where
  /-- Push `f v` onto stack `k` and jump to `next`. -/
  | push (k : K) (f : σ → Sym) (next : PC)
  /-- Peek the top of stack `k`, update internal state via `f`, and jump to `next`. -/
  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)
  /-- Pop the top of stack `k`, update internal state via `f`, and jump to `next`. -/
  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)
  /-- Update internal state via `a` and jump to `next`. -/
  | load (a : σ → σ) (next : PC)
  /-- Branch on `c v` to `nextT` or `nextF`. -/
  | branch (c : σ → Bool) (nextT nextF : PC)
  /-- Computed jump to `l v`. -/
  | goto (l : σ → PC)
  /-- Enter the sticky halted control state `none`. -/
  | halt

/-- Configuration of a micro-machine: optional active micro-PC (`none` = halted), internal state,
and uniform-alphabet stacks. -/
abbrev MicroCfg (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

def microStepCtrl {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match prog pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

lemma microStepCtrl_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    microStepCtrl prog opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match prog pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

def microStepStk {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match prog pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

lemma microStepStk_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    microStepStk prog k opc v L =
      match opc with
      | none => L
      | some pc =>
        match prog pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

def microReadHead {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match prog pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

lemma microReadHead_def {K PC σ Sym : Type} (prog : PC → MicroOp K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    microReadHead prog opc S =
      match opc with
      | none => none
      | some pc =>
        match prog pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

/-- Single deterministic micro-step of `prog` (halted configurations are sticky fixed points). -/
def microStep {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) : MicroCfg K PC σ Sym :=
  let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k))

lemma microStep_def {K PC σ Sym : Type} [DecidableEq K] (prog : PC → MicroOp K PC σ Sym)
    (cfg : MicroCfg K PC σ Sym) :
    microStep prog cfg =
      let ctrl := microStepCtrl prog cfg.1 cfg.2.1 (microReadHead prog cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ microStepStk prog k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

@[simp] theorem microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) :
    microStep prog (none, v, S) = (none, v, S) := rfl

@[simp] theorem iterate_microStep_none {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (microStep prog)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, microStep_none, ih]

theorem length_microStepStk_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (microStepStk prog k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [microStepStk]
  | some pc =>
    dsimp only [microStepStk]
    cases hpc : prog pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := List.length_tail (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

theorem length_iterate_microStep_le {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → MicroOp K PC σ Sym) (cfg : MicroCfg K PC σ Sym) (t : ℕ) (k : K) :
    (((microStep prog)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (length_microStepStk_le prog k _ _ _).trans (by omega)

inductive StmtPos {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type
  /-- The root of the statement `q`. -/
  | here (q : TM2.Stmt Γ Λ σ) : StmtPos q
  /-- A position inside the continuation of `TM2.Stmt.push`. -/
  | push {k f q} : StmtPos q → StmtPos (.push k f q)
  /-- A position inside the continuation of `TM2.Stmt.peek`. -/
  | peek {k f q} : StmtPos q → StmtPos (.peek k f q)
  /-- A position inside the continuation of `TM2.Stmt.pop`. -/
  | pop {k f q} : StmtPos q → StmtPos (.pop k f q)
  /-- A position inside the continuation of `TM2.Stmt.load`. -/
  | load {a q} : StmtPos q → StmtPos (.load a q)
  /-- A position inside the true arm of `TM2.Stmt.branch`. -/
  | branchL {c q₁ q₂} : StmtPos q₁ → StmtPos (.branch c q₁ q₂)
  /-- A position inside the false arm of `TM2.Stmt.branch`. -/
  | branchR {c q₁ q₂} : StmtPos q₂ → StmtPos (.branch c q₁ q₂)

noncomputable instance instFintypeStmtPos {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (StmtPos q) := by
  induction q with
  | push k f q ih =>
    let e : StmtPos (.push k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .push p
        left_inv := fun | .here _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | peek k f q ih =>
    let e : StmtPos (.peek k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .peek p
        left_inv := fun | .here _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | pop k f q ih =>
    let e : StmtPos (.pop k f q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .pop p
        left_inv := fun | .here _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | load a q ih =>
    let e : StmtPos (.load a q) ≃ Unit ⊕ StmtPos q :=
      { toFun := fun | .here _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .load p
        left_inv := fun | .here _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : StmtPos (.branch c q₁ q₂) ≃ Unit ⊕ (StmtPos q₁ ⊕ StmtPos q₂) :=
      { toFun := fun
          | .here _ => .inl ()
          | .branchL p => .inr (.inl p)
          | .branchR p => .inr (.inr p)
        invFun := fun
          | .inl () => .here _
          | .inr (.inl p) => .branchL p
          | .inr (.inr p) => .branchR p
        left_inv := fun | .here _ => rfl | .branchL _ => rfl | .branchR _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm
  | goto l =>
    let e : StmtPos (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm
  | halt =>
    let e : StmtPos (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm

def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ | .halt => 1

lemma one_le_stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ stmtDepth q := by cases q <;> simp [stmtDepth]

def compilePos {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (StmtPos q → PC) → StmtPos q → MicroOp K PC σ Sym
  | .push k f q, emb, .here _ => .push k f (emb (.push (.here q)))
  | .push _ _ q, emb, .push p => compilePos entry q (emb ∘ .push) p
  | .peek k f q, emb, .here _ => .peek k f (emb (.peek (.here q)))
  | .peek _ _ q, emb, .peek p => compilePos entry q (emb ∘ .peek) p
  | .pop k f q, emb, .here _ => .pop k f (emb (.pop (.here q)))
  | .pop _ _ q, emb, .pop p => compilePos entry q (emb ∘ .pop) p
  | .load a q, emb, .here _ => .load a (emb (.load (.here q)))
  | .load _ q, emb, .load p => compilePos entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .here _ =>
      .branch c (emb (.branchL (.here q₁))) (emb (.branchR (.here q₂)))
  | .branch _ q₁ _, emb, .branchL p => compilePos entry q₁ (emb ∘ .branchL) p
  | .branch _ _ q₂, emb, .branchR p => compilePos entry q₂ (emb ∘ .branchR) p
  | .goto l, _, .here _ => .goto (entry ∘ l)
  | .halt, _, .here _ => .halt

lemma microStep_compilePos {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (prog : PC → MicroOp K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : StmtPos q → PC)
    (hprog : ∀ p, prog (emb p) = compilePos entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ stmtDepth q ∧
      (microStep prog)^[d] (some (emb (.here q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : microStep prog (some (emb (.here (.push k f q))), v, S) =
        (some (emb (.push (.here q))), v, Function.update S k (f v :: S k)) := by
      simp only [microStep, microStepCtrl, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have h0 : microStep prog (some (emb (.here (.peek k f q))), v, S) =
        (some (emb (.peek (.here q))), f v (S k).head?, S) := by
      simp [microStep, microStepCtrl, microReadHead, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have h0 : microStep prog (some (emb (.here (.pop k f q))), v, S) =
        (some (emb (.pop (.here q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [microStep, microStepCtrl, microReadHead, hprog (.here _), compilePos]
      congr 1; congr 1; funext k'
      simp only [microStepStk, hprog (.here _), compilePos]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have h0 : microStep prog (some (emb (.here (.load a q))), v, S) =
        (some (emb (.load (.here q))), a v, S) := by
      simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchR (.here q₂))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₂ (emb ∘ .branchR) (fun p ↦ hprog (.branchR p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : microStep prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.branchL (.here q₁))), v, S) := by
        simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, hcv]
      rcases ih₁ (emb ∘ .branchL) (fun p ↦ hprog (.branchL p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [microStep, microStepCtrl, microStepStk, hprog (.here _), compilePos, TM2.stepAux]

section UniformNormalization

def stmtPushCount {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => stmtPushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushCount q
  | .branch _ q₁ q₂ => stmtPushCount q₁ + stmtPushCount q₂
  | .goto _ | .halt => 0

def stmtPushLookup {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (stmtPushCount q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ stmtPushLookup k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => stmtPushLookup k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ stmtPushLookup k q₁ j s) (fun j ↦ stmtPushLookup k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

abbrev RawSym (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (stmtPushCount (tm.m l)) × tm.σ)

instance instFintypeRawSym (tm : FinTM2) : Fintype (RawSym tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

def evalRawSym (tm : FinTM2) (k : tm.K) : RawSym tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; stmtPushLookup k (tm.m l) idx s

def compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (stmtPushCount q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (compileStmtUni eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (compileStmtUni eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (compileStmtUni eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (compileStmtUni eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

def decodeUniCfg {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end UniformNormalization

lemma stepAux_compileStmtUni {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ nσ C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin nσ)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (stmtPushCount q) × σ → Fin C)
    (hmk : ∀ (i : Fin (stmtPushCount q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = stmtPushLookup k q i s)
    (v : Fin nσ) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    decodeUniCfg eK eΛ eσ ev (TM2.stepAux (compileStmtUni eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [stmtPushLookup] using hmk (Fin.last (stmtPushCount q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (stmtPushCount q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (stmtPushCount q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          stmtPushLookup k' q j s := fun j s k' ↦ by
      simpa [stmtPushLookup] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [compileStmtUni, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [compileStmtUni, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · try dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.natAdd (stmtPushCount q₁) j) s k'
    · try dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [stmtPushLookup] using hmk (Fin.castAdd (stmtPushCount q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [compileStmtUni, TM2.stepAux, decodeUniCfg]⟩

/-- Bundled uniform finite-stack micro-machine compiled from a `Turing.FinTM2`. -/
structure MicroCompiled (tm : FinTM2) where
  /-- Number of stacks (`Fin nK`). -/
  nK : ℕ
  /-- Number of active micro-PCs (`Fin nPC`). -/
  nPC : ℕ
  /-- Number of internal states (`Fin nσ`). -/
  nσ : ℕ
  /-- Size of the uniform symbol alphabet (`Fin C`). -/
  C : ℕ
  /-- Stack index equivalence `tm.K ≃ Fin nK`. -/
  eK : tm.K ≃ Fin nK
  /-- Evaluation of uniform symbols into each stack's original alphabet. -/
  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)
  /-- Injection of input-stack symbols `tm.Γ tm.k₀` into `Fin C`. -/
  inSym : tm.Γ tm.k₀ → Fin C
  /-- `ev tm.k₀` inverts `inSym`. -/
  inSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a
  /-- `inSym` is injective. -/
  inSym_injective : Function.Injective inSym
  /-- Initial active micro-PC corresponding to `tm.main`. -/
  pcMain : Fin nPC
  /-- Initial internal state corresponding to `tm.initialState`. -/
  vInit : Fin nσ
  /-- Micro-instruction table. -/
  prog : Fin nPC → MicroOp (Fin nK) (Fin nPC) (Fin nσ) (Fin C)
  /-- Upper bound on the number of micro-steps per macro-step of `tm`. -/
  maxDepth : ℕ
  /-- `maxDepth` is strictly positive. -/
  maxDepth_pos : 0 < maxDepth
  /-- Simulation soundness: if `tm` outputs `L'` from `L` in at most `T` macro-steps, then after
  `maxDepth * T` micro-steps from the initial configuration (`L.map inSym` on stack `eK tm.k₀`), the
  micro-machine is halted and the top of stack `eK tm.k₁` evaluates under `ev tm.k₁` to `L'.head?`. -/
  simulate_outputsInTime :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : MicroCfg (Fin nK) (Fin nPC) (Fin nσ) (Fin C) :=
          (some pcMain, vInit, fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
        let res := (microStep prog)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

lemma compileFinTM2_sim {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
    let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
    let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
    let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
    let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
    let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
      fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, StmtPos (mUni l)
    let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
    let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
    let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
    let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : MicroCfg (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map inSym else [])
    let res := (microStep prog)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (inSym a) = some a := fun a ↦ by simp [ev, inSym, evalRawSym]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin nσ) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (microStep prog)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : decodeUniCfg eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
        simpa [decodeUniCfg, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [decodeUniCfg, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (decodeUniCfg eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, iterate_bind_none] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (stmtPushCount (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = stmtPushLookup k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, evalRawSym]
        have ⟨hinv, hdec⟩ := stepAux_compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (decodeUniCfg eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (decodeUniCfg eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [iterate_bind_some_step tm.step s hs1] at hst
        have hprog_l : ∀ p : StmtPos (mUni l),
            prog (ePC ⟨l, p⟩) = compilePos entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [prog]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := microStep_compilePos entry prog (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (microStep prog)^[d₁] (Option.map entry (some l), v, S) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map inSym else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [if_neg (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine cfg_ext (by simp [decodeUniCfg, initList]) (by simp [decodeUniCfg, initList]) fun k ↦ ?_
    dsimp only [decodeUniCfg, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl, List.filterMap_map]
      have hflt : L.filterMap (ev tm.k₀ ∘ inSym) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ inSym) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [if_neg (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (decodeUniCfg eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((microStep prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
  dsimp only
  have hres_eq :
      (microStep prog)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
    rcases hr : (microStep prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact iterate_microStep_none prog v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((microStep prog)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
      exact hev

/-- Compiles any `tm : Turing.FinTM2` into a uniform finite-stack `MicroCompiled tm`. -/
noncomputable def compileFinTM2 (tm : FinTM2) : MicroCompiled tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : RawSym tm ≃ Fin (Fintype.card (RawSym tm)) := Fintype.equivFin (RawSym tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let nσ := Fintype.card tm.σ; let C := Fintype.card (RawSym tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ evalRawSym tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin nσ) :=
    fun l ↦ compileStmtUni eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, StmtPos (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → MicroOp (Fin nK) (Fin (Fintype.card PC)) (Fin nσ) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      compilePos entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ stmtDepth (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, stmtDepth (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ stmtDepth (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := one_le_stmtDepth (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let inSym : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, nPC := Fintype.card PC, nσ := nσ, C := C, eK := eK, ev := ev,
    inSym := inSym,
    inSym_ev := fun a ↦ by simp [ev, inSym, evalRawSym],
    inSym_injective := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    pcMain := entry (eΛ tm.main), vInit := eσ tm.initialState, prog := prog,
    maxDepth := maxDepth, maxDepth_pos := hDepth_pos,
    simulate_outputsInTime := fun hout ↦ by exact compileFinTM2_sim hout }

end Computability

end

end PLM48

section PLM49

section

namespace Computability

open Turing

def bitWidth : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

lemma bitWidth_pos (N : ℕ) : 0 < bitWidth N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [bitWidth]

theorem lt_two_pow_bitWidth {N x : ℕ} (hx : x < N) : x < 2 ^ bitWidth N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [bitWidth]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

def decodeNatBits : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ)

@[simp] lemma decodeNatBits_zero (f : Fin 0 → Bool) : decodeNatBits f = 0 := rfl

@[simp] lemma decodeNatBits_succ {w : ℕ} (f : Fin (w + 1) → Bool) :
    decodeNatBits f = (if f 0 then 1 else 0) + 2 * decodeNatBits (f ∘ Fin.succ) := rfl

lemma decodeNatBits_encode {w x : ℕ} (hx : x < 2 ^ w) :
    decodeNatBits (fun i : Fin w ↦ Nat.testBit x i.1) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [decodeNatBits_succ]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.1) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.1) := by
      funext i; simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

def encodeOptFinBits (N : ℕ) (o : Option (Fin N)) (i : Fin (bitWidth (N + 1))) : Bool :=
  Nat.testBit (match o with | none => 0 | some x => x.1 + 1) i.1

def decodeOptFinBits (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) : Option (Fin N) :=
  match decodeNatBits f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

lemma decodeOptFinBits_def (N : ℕ) (f : Fin (bitWidth (N + 1)) → Bool) :
    decodeOptFinBits N f =
      match decodeNatBits f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

@[simp] theorem decodeOptFinBits_encodeOptFinBits (N : ℕ) (o : Option (Fin N)) :
    decodeOptFinBits N (encodeOptFinBits N o) = o := by
  cases o with
  | none =>
    have hd : decodeNatBits (encodeOptFinBits N none) = 0 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.zero_lt_succ N))
    rw [decodeOptFinBits_def, hd]
  | some x =>
    have hd : decodeNatBits (encodeOptFinBits N (some x)) = x.1 + 1 :=
      decodeNatBits_encode (lt_two_pow_bitWidth (Nat.succ_lt_succ x.2))
    rw [decodeOptFinBits_def, hd]; simp [x.2]

def encodeCtrlBits (nPC nσ : ℕ) (opc : Option (Fin nPC)) (v : Fin nσ)
    (i : Fin (bitWidth (nPC + 1) + bitWidth nσ)) : Bool :=
  if h : i.1 < bitWidth (nPC + 1) then encodeOptFinBits nPC opc ⟨i.1, h⟩
  else Nat.testBit v.1 (i.1 - bitWidth (nPC + 1))

def decodeCtrlBits (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    Option (Fin nPC) × Option (Fin nσ) :=
  let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
  let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
    f ⟨bitWidth (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
  (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none)

lemma decodeCtrlBits_def (nPC nσ : ℕ) (f : Fin (bitWidth (nPC + 1) + bitWidth nσ) → Bool) :
    decodeCtrlBits nPC nσ f =
      let opc := decodeOptFinBits nPC (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
      let vn := decodeNatBits (fun i : Fin (bitWidth nσ) ↦
        f ⟨bitWidth (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
      (opc, if hv : vn < nσ then some ⟨vn, hv⟩ else none) := rfl

@[simp] theorem decodeCtrlBits_encodeCtrlBits {nPC nσ : ℕ}
    (opc : Option (Fin nPC)) (v : Fin nσ) :
    decodeCtrlBits nPC nσ (encodeCtrlBits nPC nσ opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (bitWidth (nPC + 1)) ↦
      encodeCtrlBits nPC nσ opc v ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) =
      encodeOptFinBits nPC opc := by
    funext i; simp [encodeCtrlBits, i.2]
  have h2 : decodeNatBits (fun i : Fin (bitWidth nσ) ↦
      encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) = v.1 := by
    have hf : (fun i : Fin (bitWidth nσ) ↦
        encodeCtrlBits nPC nσ opc v ⟨bitWidth (nPC + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) =
        (fun i : Fin (bitWidth nσ) ↦ Nat.testBit v.1 i.1) := by
      funext i
      simp [encodeCtrlBits, show ¬ (bitWidth (nPC + 1) + i.1 < bitWidth (nPC + 1)) by omega]
    rw [hf]; exact decodeNatBits_encode (lt_two_pow_bitWidth v.2)
  rw [decodeCtrlBits_def]; dsimp only
  rw [h1, decodeOptFinBits_encodeOptFinBits, h2]
  simp [v.2]

abbrev microBCtrl {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.nPC + 1) + bitWidth M.nσ

abbrev microBSym {tm : FinTM2} (M : MicroCompiled tm) : ℕ :=
  bitWidth (M.C + 1)

lemma microBSym_def {tm : FinTM2} (M : MicroCompiled tm) :
    microBSym M = bitWidth (M.C + 1) := rfl

def microRelInitCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBCtrl M) → Bool) → Bool := fun w ↦
  decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit))

lemma microRelInitCtrl_def {tm : FinTM2} (M : MicroCompiled tm) (w : Fin (microBCtrl M) → Bool) :
    microRelInitCtrl M w = decide (decodeCtrlBits M.nPC M.nσ w = (some M.pcMain, some M.vInit)) :=
  rfl

def microRelCtrl {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (2 * microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let c1 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := microStepCtrl M.prog c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

lemma microRelCtrl_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (2 * microBCtrl M + microBSym M) → Bool) :
    microRelCtrl M w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let c1 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := microStepCtrl M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

def microRelHead {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) :
    (Fin (microBCtrl M + 2 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let hs := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.prog pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

lemma microRelHead_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK)
    (w : Fin (microBCtrl M + 2 * microBSym M) → Bool) :
    microRelHead M k w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let hs := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

def microRelCell {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (microBCtrl M + 4 * microBSym M) → Bool) → Bool := fun w ↦
  let c0 := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let left := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let right := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  let next := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.1,
      by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.prog pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

lemma microRelCell_def {tm : FinTM2} (M : MicroCompiled tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (microBCtrl M + 4 * microBSym M) → Bool) :
    microRelCell M k isZero isLast w =
      let c0 := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let left := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let right := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 2 * microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      let next := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + 3 * microBSym M + i.1,
          by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

def microRelFixSym {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C)) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  decide (decodeOptFinBits M.C w = o)

lemma microRelFixSym_def {tm : FinTM2} (M : MicroCompiled tm) (o : Option (Fin M.C))
    (w : Fin (microBSym M) → Bool) :
    microRelFixSym M o w = decide (decodeOptFinBits M.C w = o) := rfl

def microRelWitnessCell {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C) :
    (Fin (microBSym M) → Bool) → Bool := fun w ↦
  match decodeOptFinBits M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

lemma microRelWitnessCell_def {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (w : Fin (microBSym M) → Bool) :
    microRelWitnessCell M inR w =
      match decodeOptFinBits M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

def microRelWitnessBlank {tm : FinTM2} (M : MicroCompiled tm) :
    (Fin (microBSym M + microBSym M) → Bool) → Bool := fun w ↦
  let prev := decodeOptFinBits M.C
    fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
  let cur := decodeOptFinBits M.C
    fun i ↦ w ⟨microBSym M + i.1, Nat.add_lt_add_left i.2 _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

lemma microRelWitnessBlank_def {tm : FinTM2} (M : MicroCompiled tm)
    (w : Fin (microBSym M + microBSym M) → Bool) :
    microRelWitnessBlank M w =
      let prev := decodeOptFinBits M.C
        fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
      let cur := decodeOptFinBits M.C
        fun i ↦ w ⟨microBSym M + i.1, Nat.add_lt_add_left i.2 _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

def microRelAccept {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool) :
    (Fin (microBCtrl M + microBSym M) → Bool) → Bool := fun w ↦
  let c := decodeCtrlBits M.nPC M.nσ
    fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
  let top := decodeOptFinBits M.C
    fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => isAcceptSym sym
  | _, _, _ => false

lemma microRelAccept_def {tm : FinTM2} (M : MicroCompiled tm) (isAcceptSym : Fin M.C → Bool)
    (w : Fin (microBCtrl M + microBSym M) → Bool) :
    microRelAccept M isAcceptSym w =
      let c := decodeCtrlBits M.nPC M.nσ
        fun i ↦ w ⟨i.1, by dsimp only [microBCtrl] at i ⊢; omega⟩
      let top := decodeOptFinBits M.C
        fun i ↦ w ⟨microBCtrl M + i.1, by dsimp only [microBCtrl, microBSym] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => isAcceptSym sym
      | _, _, _ => false := rfl

def microAuxBound {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (isAcceptSym : Fin M.C → Bool) : ℕ :=
  let b1 := max (compileBoolRel (microRelInitCtrl M)).2 (compileBoolRel (microRelCtrl M)).2
  let b2 := max (compileBoolRel (microRelFixSym M none)).2
    (max (compileBoolRel (microRelWitnessCell M inR)).2
      (max (compileBoolRel (microRelWitnessBlank M)).2
        (compileBoolRel (microRelAccept M isAcceptSym)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (compileBoolRel (microRelHead M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (compileBoolRel (microRelFixSym M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

lemma compile_initCtrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelInitCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma compile_ctrl_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelCtrl M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma compile_fixNone_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelFixSym M none)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma compile_witnessCell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessCell M inR)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma compile_witnessBlank_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelWitnessBlank M)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma compile_accept_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (compileBoolRel (microRelAccept M acc)).2 ≤ microAuxBound M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma compile_head_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (compileBoolRel (microRelHead M k)).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup (f := fun k' ↦ (compileBoolRel (microRelHead M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma compile_fixSome_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (compileBoolRel (microRelFixSym M (some c))).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup (f := fun c' ↦ (compileBoolRel (microRelFixSym M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma compile_cell_le {tm : FinTM2} (M : MicroCompiled tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (compileBoolRel (microRelCell M k z l)).2 ≤ microAuxBound M inR acc :=
  le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (compileBoolRel (microRelCell M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

/-- Instance-level spacetime parameters of a Cook–Levin tableau for `M : MicroCompiled tm`. -/
structure TableauParams (tm : FinTM2) where
  /-- Compiled uniform finite-stack micro-machine. -/
  M : MicroCompiled tm
  /-- Witness-symbol injection `Bool → Fin M.C` (with `inR false ≠ inR true`). -/
  inR : Bool → Fin M.C
  /-- Injectivity of `inR`. -/
  inR_injective : Function.Injective inR
  /-- Predicate identifying symbols in `Fin M.C` that decode to the accepting output symbol. -/
  isAcceptSym : Fin M.C → Bool
  /-- Encoded input prefix on stack `k₀` (already mapped into `Fin M.C`). -/
  inSyms : List (Fin M.C)
  /-- Witness length budget `Q` (corresponding to `q.eval n`). -/
  Q : ℕ
  /-- Number of simulated micro-steps `T`. -/
  T : ℕ
  /-- Stack depth envelope `S`, satisfying `inSyms.length + Q + T + 1 ≤ S`. -/
  S : ℕ
  /-- Stack envelope condition ensuring neither initial input+witness nor `T` pushes can overflow
  `S` (leaving top cell `S - 1` strictly empty at every step `t ≤ T`). -/
  hS : inSyms.length + Q + T + 1 ≤ S

namespace TableauParams

variable {tm : FinTM2} (P : TableauParams tm)

lemma S_pos : 0 < P.S := by have := P.hS; omega

def rowStride : ℕ := microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M

lemma rowStride_def : P.rowStride = microBCtrl P.M + microBSym P.M + P.M.nK * P.S * microBSym P.M :=
  rfl

def numBaseVars : ℕ := (P.T + 1) * P.rowStride

lemma numBaseVars_def : P.numBaseVars = (P.T + 1) * P.rowStride := rfl

def ctrlVar (t b : ℕ) : ℕ := t * P.rowStride + b

lemma ctrlVar_def (t b : ℕ) : P.ctrlVar t b = t * P.rowStride + b := rfl

def headVar (t b : ℕ) : ℕ := t * P.rowStride + microBCtrl P.M + b

lemma headVar_def (t b : ℕ) : P.headVar t b = t * P.rowStride + microBCtrl P.M + b := rfl

def cellVar (t k j b : ℕ) : ℕ :=
  t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b

lemma cellVar_def (t k j b : ℕ) :
    P.cellVar t k j b =
      t * P.rowStride + microBCtrl P.M + microBSym P.M + (k * P.S + j) * microBSym P.M + b := rfl

lemma ctrlVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBCtrl P.M) :
    P.ctrlVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + b < (t + 1) * P.rowStride := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma headVar_lt {t b : ℕ} (ht : t ≤ P.T) (hb : b < microBSym P.M) :
    P.headVar t b < P.numBaseVars := by
  have h1 : microBCtrl P.M + microBSym P.M ≤ P.rowStride := by dsimp only [rowStride]; omega
  have h2 : t * P.rowStride + microBCtrl P.M + b < (t + 1) * P.rowStride := by
    rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma cellVar_lt {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < microBSym P.M) : P.cellVar t k j b < P.numBaseVars := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
  have hkjb : (k * P.S + j) * microBSym P.M + b < P.M.nK * P.S * microBSym P.M := by
    calc (k * P.S + j) * microBSym P.M + b
        < (k * P.S + j) * microBSym P.M + microBSym P.M := Nat.add_lt_add_left hb _
      _ = (k * P.S + j + 1) * microBSym P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * microBSym P.M := Nat.mul_le_mul_right _ hkj
  have hrow : microBCtrl P.M + microBSym P.M + ((k * P.S + j) * microBSym P.M + b) <
      P.rowStride := by
    dsimp only [rowStride]; omega
  have h2 : P.cellVar t k j b < (t + 1) * P.rowStride := by
    dsimp only [cellVar]; rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

def wiresCtrl (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) : Fin P.numBaseVars :=
  ⟨P.ctrlVar t i.1, P.ctrlVar_lt ht i.2⟩

@[simp] 
lemma wiresCtrl_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBCtrl P.M)) :
    (P.wiresCtrl t ht i).1 = P.ctrlVar t i.1 := rfl

def wiresHead (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.headVar t i.1, P.headVar_lt ht i.2⟩

@[simp] 
lemma wiresHead_val (t : ℕ) (ht : t ≤ P.T) (i : Fin (microBSym P.M)) :
    (P.wiresHead t ht i).1 = P.headVar t i.1 := rfl

def wiresCell (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) : Fin P.numBaseVars :=
  ⟨P.cellVar t k.1 j i.1, P.cellVar_lt ht k.2 hj i.2⟩

lemma wiresCell_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    P.wiresCell t ht k j hj i = ⟨P.cellVar t k.1 j i.1, P.cellVar_lt ht k.2 hj i.2⟩ := rfl

@[simp] 
lemma wiresCell_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBSym P.M)) :
    (P.wiresCell t ht k j hj i).1 = P.cellVar t k.1 j i.1 := rfl

def appendWires {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩

lemma appendWires_def {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    appendWires u v i = if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩ := rfl

@[simp] 
lemma appendWires_val {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (appendWires u v i).1 =
      if h : i.1 < m₁ then (u ⟨i.1, h⟩).1 else (v ⟨i.1 - m₁, by omega⟩).1 := by
  dsimp only [appendWires]; split_ifs <;> rfl

lemma comp_appendWires_left {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ appendWires u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = base (u i) := by
  simp [Function.comp_apply, appendWires, i.2]

lemma comp_appendWires_right {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ appendWires u v) ⟨m₁ + i.1, Nat.add_lt_add_left i.2 _⟩ = base (v i) := by
  simp [Function.comp_apply, appendWires, show ¬ (m₁ + i.1 < m₁) by omega]

def wiresCtrlStep (t : ℕ) (ht : t < P.T) :
    Fin (2 * microBCtrl P.M + microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t (Nat.le_of_lt ht) ⟨i.1, h1⟩
  else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
    P.wiresHead t (Nat.le_of_lt ht) ⟨i.1 - microBCtrl P.M, by omega⟩
  else P.wiresCtrl (t + 1) ht ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩

lemma wiresCtrlStep_def (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    P.wiresCtrlStep t ht i =
      if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t (Nat.le_of_lt ht) ⟨i.1, h1⟩
      else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
        P.wiresHead t (Nat.le_of_lt ht) ⟨i.1 - microBCtrl P.M, by omega⟩
      else P.wiresCtrl (t + 1) ht ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp] 
lemma wiresCtrlStep_val (t : ℕ) (ht : t < P.T) (i : Fin (2 * microBCtrl P.M + microBSym P.M)) :
    (P.wiresCtrlStep t ht i).1 =
      if i.1 < microBCtrl P.M then P.ctrlVar t i.1
      else if i.1 < microBCtrl P.M + microBSym P.M then P.headVar t (i.1 - microBCtrl P.M)
      else P.ctrlVar (t + 1) (i.1 - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresCtrlStep, wiresCtrl, wiresHead]; split_ifs <;> rfl

def wiresHeadCheck (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (microBCtrl P.M + 2 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t ht ⟨i.1, h1⟩
  else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
    P.wiresHead t ht ⟨i.1 - microBCtrl P.M, by omega⟩
  else P.wiresCell t ht k 0 P.S_pos ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩

lemma wiresHeadCheck_def (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    P.wiresHeadCheck t ht k i =
      if h1 : i.1 < microBCtrl P.M then P.wiresCtrl t ht ⟨i.1, h1⟩
      else if h2 : i.1 < microBCtrl P.M + microBSym P.M then
        P.wiresHead t ht ⟨i.1 - microBCtrl P.M, by omega⟩
      else P.wiresCell t ht k 0 P.S_pos ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩ := rfl

@[simp] 
lemma wiresHeadCheck_val (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (microBCtrl P.M + 2 * microBSym P.M)) :
    (P.wiresHeadCheck t ht k i).1 =
      if i.1 < microBCtrl P.M then P.ctrlVar t i.1
      else if i.1 < microBCtrl P.M + microBSym P.M then P.headVar t (i.1 - microBCtrl P.M)
      else P.cellVar t k.1 0 (i.1 - (microBCtrl P.M + microBSym P.M)) := by
  dsimp only [wiresHeadCheck, wiresCtrl, wiresHead, wiresCell]; split_ifs <;> rfl

def wiresCellStep (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (microBCtrl P.M + 4 * microBSym P.M) → Fin P.numBaseVars := fun i ↦
  let ht0 := Nat.le_of_lt ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.1 < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.1, h0⟩
  else if h1 : i.1 < microBCtrl P.M + microBSym P.M then
    P.wiresCell t ht0 k jLeft hjL ⟨i.1 - microBCtrl P.M, by omega⟩
  else if h2 : i.1 < microBCtrl P.M + 2 * microBSym P.M then
    P.wiresCell t ht0 k j hj ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩
  else if h3 : i.1 < microBCtrl P.M + 3 * microBSym P.M then
    P.wiresCell t ht0 k jRight hjR ⟨i.1 - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
  else P.wiresCell (t + 1) ht k j hj ⟨i.1 - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩

lemma wiresCellStep_def (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    P.wiresCellStep t ht k j hj i =
      let ht0 := Nat.le_of_lt ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.1 < microBCtrl P.M then P.wiresCtrl t ht0 ⟨i.1, h0⟩
      else if h1 : i.1 < microBCtrl P.M + microBSym P.M then
        P.wiresCell t ht0 k jLeft hjL ⟨i.1 - microBCtrl P.M, by omega⟩
      else if h2 : i.1 < microBCtrl P.M + 2 * microBSym P.M then
        P.wiresCell t ht0 k j hj ⟨i.1 - (microBCtrl P.M + microBSym P.M), by omega⟩
      else if h3 : i.1 < microBCtrl P.M + 3 * microBSym P.M then
        P.wiresCell t ht0 k jRight hjR ⟨i.1 - (microBCtrl P.M + 2 * microBSym P.M), by omega⟩
      else P.wiresCell (t + 1) ht k j hj ⟨i.1 - (microBCtrl P.M + 3 * microBSym P.M), by omega⟩ :=
  rfl

@[simp] 
lemma wiresCellStep_val (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (microBCtrl P.M + 4 * microBSym P.M)) :
    (P.wiresCellStep t ht k j hj i).1 =
      if i.1 < microBCtrl P.M then P.ctrlVar t i.1
      else if i.1 < microBCtrl P.M + microBSym P.M then
        P.cellVar t k.1 (j - 1) (i.1 - microBCtrl P.M)
      else if i.1 < microBCtrl P.M + 2 * microBSym P.M then
        P.cellVar t k.1 j (i.1 - (microBCtrl P.M + microBSym P.M))
      else if i.1 < microBCtrl P.M + 3 * microBSym P.M then
        P.cellVar t k.1 (if j + 1 < P.S then j + 1 else j)
          (i.1 - (microBCtrl P.M + 2 * microBSym P.M))
      else P.cellVar (t + 1) k.1 j (i.1 - (microBCtrl P.M + 3 * microBSym P.M)) := by
  dsimp only [wiresCellStep, wiresCtrl, wiresCell]; split_ifs <;> rfl

def initCellGadget (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : GSpec P.numBaseVars :=
  let w := P.wiresCell 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.inSyms.length then
      ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
    else if j < P.inSyms.length + P.Q then
      ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
    else
      ⟨microBSym P.M, microRelFixSym P.M none, w⟩
  else
    ⟨microBSym P.M, microRelFixSym P.M none, w⟩

lemma initCellGadget_def (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.initCellGadget k j hj =
      let w := P.wiresCell 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.inSyms.length then
          ⟨microBSym P.M, microRelFixSym P.M (some (P.inSyms[j]'hj_in)), w⟩
        else if j < P.inSyms.length + P.Q then
          ⟨microBSym P.M, microRelWitnessCell P.M P.inR, w⟩
        else
          ⟨microBSym P.M, microRelFixSym P.M none, w⟩
      else
        ⟨microBSym P.M, microRelFixSym P.M none, w⟩ := rfl

def witnessBlankGadget (r : ℕ) (hr : r + 1 < P.Q) : GSpec P.numBaseVars :=
  have hj0 : P.inSyms.length + r < P.S := by have := P.hS; omega
  have hj1 : P.inSyms.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
    appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r) hj0)
      (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1)) hj1)⟩

lemma witnessBlankGadget_def (r : ℕ) (hr : r + 1 < P.Q) :
    P.witnessBlankGadget r hr =
      ⟨microBSym P.M + microBSym P.M, microRelWitnessBlank P.M,
        appendWires (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + r)
          (by have := P.hS; omega))
          (P.wiresCell 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.inSyms.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

def stepGadgets (t : ℕ) (ht : t < P.T) : List (GSpec P.numBaseVars) :=
  (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
      P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
        P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.1 == 0) (j.1 + 1 == P.S),
          P.wiresCellStep t ht k j.1 j.2⟩ : GSpec P.numBaseVars))

lemma stepGadgets_def (t : ℕ) (ht : t < P.T) :
    P.stepGadgets t ht =
      (⟨2 * microBCtrl P.M + microBSym P.M, microRelCtrl P.M,
          P.wiresCtrlStep t ht⟩ : GSpec P.numBaseVars) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨microBCtrl P.M + 2 * microBSym P.M, microRelHead P.M k,
            P.wiresHeadCheck t (Nat.le_of_lt ht) k⟩ : GSpec P.numBaseVars)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨microBCtrl P.M + 4 * microBSym P.M, microRelCell P.M k (j.1 == 0) (j.1 + 1 == P.S),
              P.wiresCellStep t ht k j.1 j.2⟩ : GSpec P.numBaseVars)) := rfl

/-- Complete ordered list of Boolean relation gadgets for the Cook–Levin tableau:
1. Initial control `ctrl(0)`
2. Initial stack cells `(0, k, j)` for `k < nK`, `j < S`
3. Monotone witness-blankness gadgets on `k₀` for `r < Q - 1`
4. Step transition gadgets for `t < T`
5. Final acceptance gadget at `(ctrl(T), cell(T, k₁, 0))`. -/
def tableauGadgets : List (GSpec P.numBaseVars) :=
  [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.initCellGadget k j.1 j.2) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.1 hr)
    fun r _ ↦ by have := r.2; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.1 t.2) ++
  [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
    appendWires (P.wiresCtrl P.T le_rfl) (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩]

lemma tableauGadgets_def :
    P.tableauGadgets =
      [⟨microBCtrl P.M, microRelInitCtrl P.M, P.wiresCtrl 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.initCellGadget k j.1 j.2) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.witnessBlankGadget r.1 hr)
        fun r _ ↦ by have := r.2; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.stepGadgets t.1 t.2) ++
      [⟨microBCtrl P.M + microBSym P.M, microRelAccept P.M P.isAcceptSym,
        appendWires (P.wiresCtrl P.T le_rfl)
          (P.wiresCell P.T le_rfl (P.M.eK tm.k₁) 0 P.S_pos)⟩] := rfl

theorem tableauGadgets_aux_le :
    ∀ g ∈ P.tableauGadgets,
      (compileBoolRel g.2.1).2 ≤ microAuxBound P.M P.inR P.isAcceptSym := by
  intro g hg
  simp only [tableauGadgets, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact compile_initCtrl_le P.M P.inR P.isAcceptSym
  · dsimp only [initCellGadget]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      by_cases h1 : j.1 < P.inSyms.length
      · rw [dif_pos h1]; exact compile_fixSome_le P.M P.inR P.isAcceptSym _
      · rw [dif_neg h1]
        by_cases h2 : j.1 < P.inSyms.length + P.Q
        · rw [if_pos h2]; exact compile_witnessCell_le P.M P.inR P.isAcceptSym
        · rw [if_neg h2]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
    · rw [if_neg hk]; exact compile_fixNone_le P.M P.inR P.isAcceptSym
  · exact compile_witnessBlank_le P.M P.inR P.isAcceptSym
  · simp only [stepGadgets, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact compile_ctrl_le P.M P.inR P.isAcceptSym
    · exact compile_head_le P.M P.inR P.isAcceptSym k
    · exact compile_cell_le P.M P.inR P.isAcceptSym k _ _
  · exact compile_accept_le P.M P.inR P.isAcceptSym

/-- The canonical 3-SAT instance produced by compiling `P.tableauGadgets`. -/
def tableauInstance : ThreeSATInstance :=
  instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets P.tableauGadgets_aux_le

lemma tableauInstance_def :
    P.tableauInstance =
      instGadgetList (microAuxBound P.M P.inR P.isAcceptSym) P.tableauGadgets
        P.tableauGadgets_aux_le := rfl

end TableauParams

end Computability

end

end PLM49
