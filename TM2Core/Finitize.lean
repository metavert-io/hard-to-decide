/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, Hard to Decide (2026), https://github.com/metavert-io/hard-to-decide.
-/
import TM2Core.PolyTime

/-!
# Finite stack alphabets

`TM2Fin.finitize`: a polynomial-time `FinTM2` whose output alphabet is finite can be replaced by one with
every stack alphabet finite, with the same step count. The new machine restricts each stack to the symbols
the program can ever push there, plus the input and output alphabets (`restrictTM`). Statements that ask for
`Turing.TM2ComputableInPolyTime` with finite stack alphabets (as the Left to Solve complexity statements do)
can then use machines built with PaperLib's combinators, whose intermediate alphabets need not be finite.
-/

namespace TM2Fin

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Symbols a statement can push, as sigma pairs (stack, symbol). -/
def pushSig : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushSig q
  | .peek _ _ q => pushSig q
  | .pop _ _ q => pushSig q
  | .load _ q => pushSig q
  | .branch _ q₁ q₂ => pushSig q₁ ∪ pushSig q₂
  | .goto _ => ∅
  | .halt => ∅

/-- With finitely many internal states, a statement can push only finitely many symbols. -/
theorem pushSig_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushSig q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- Restricted alphabets. -/
abbrev RΓ (P : ∀ k, Γ k → Prop) : K → Type := fun k => {x : Γ k // P k x}

/-- Translate a statement to the restricted alphabets. -/
def trStmt (P : ∀ k, Γ k → Prop) :
    (q : TM2.Stmt Γ Λ σ) → (∀ s ∈ pushSig q, P s.1 s.2) → TM2.Stmt (RΓ P) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h ⟨k, f v⟩ (Or.inl ⟨v, rfl⟩)⟩)
      (trStmt P q (fun s hs => h s (Or.inr hs)))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (trStmt P q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (trStmt P q h)
  | .load a q, h => .load a (trStmt P q h)
  | .branch c q₁ q₂, h => .branch c (trStmt P q₁ (fun s hs => h s (Or.inl hs)))
      (trStmt P q₂ (fun s hs => h s (Or.inr hs)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

/-- Forget the restriction on a configuration. -/
def projCfg (P : ∀ k, Γ k → Prop) (c : TM2.Cfg (RΓ P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

/-- Forgetting the restriction is injective on configurations. -/
theorem projCfg_injective (P : ∀ k, Γ k → Prop) : Function.Injective (projCfg (Λ := Λ) (σ := σ) P) := by
  intro c d h
  rcases c with ⟨l, v, S⟩
  rcases d with ⟨l', v', S'⟩
  simp only [projCfg, TM2.Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  have : S = S' := funext fun k =>
    List.map_injective_iff.mpr Subtype.val_injective (congrFun h3 k)
  subst this; rfl

/-- A statement of the restricted machine projects to the same statement of the original one. -/
theorem stepAux_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ s ∈ pushSig q, P s.1 s.2) (v : σ) (S : ∀ k, List (RΓ P k)) :
    TM2.stepAux q v (fun k => (S k).map Subtype.val) =
      projCfg P (TM2.stepAux (trStmt P q h) v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [← ih]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [List.head?_map]
    exact ih h _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, trStmt]
    rw [List.head?_map, ← ih h _ (Function.update S k (S k).tail)]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (RΓ P i)) => x.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [TM2.stepAux, trStmt]
    exact ih h _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, trStmt]
    cases c v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto l => rfl
  | halt => rfl

/-- One step of the restricted machine projects to one step of the original one. -/
theorem step_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ pushSig (m l), P s.1 s.2) (c : TM2.Cfg (RΓ P) Λ σ) :
    TM2.step m (projCfg P c) = (TM2.step (fun l => trStmt P (m l) (hm l)) c).map (projCfg P) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [TM2.step, projCfg, Option.map_some]
    exact congrArg some (stepAux_tr P (m l) (hm l) v S)

/-- The restricted machine runs in lock step with the original one: `n` steps project to `n` steps. -/
theorem iterate_tr [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ pushSig (m l), P s.1 s.2) (n : ℕ) (c : TM2.Cfg (RΓ P) Λ σ) :
    (flip bind (TM2.step m))^[n] (some (projCfg P c)) =
      ((flip bind (TM2.step (fun l => trStmt P (m l) (hm l))))^[n] (some c)).map (projCfg P) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (flip bind (TM2.step m))^[n] (TM2.step m (projCfg P c)) =
      ((flip bind (TM2.step (fun l => trStmt P (m l) (hm l))))^[n]
        (TM2.step (fun l => trStmt P (m l) (hm l)) c)).map (projCfg P)
    rw [step_tr P m hm c]
    rcases TM2.step (fun l => trStmt P (m l) (hm l)) c with _ | c'
    · simp only [Option.map_none]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihn
    · exact ih c'

end Restrict

/-- The predicate of reachable symbols of a machine. -/
def reach (tm : FinTM2) : ∀ k, tm.Γ k → Prop :=
  fun k x => k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, x⟩ : Σ k, tm.Γ k) ∈ ⋃ l, pushSig (tm.m l)

/-- Every symbol that a statement of the program can push is reachable. -/
theorem reach_push (tm : FinTM2) (l : tm.Λ) : ∀ s ∈ pushSig (tm.m l), reach tm s.1 s.2 :=
  fun s hs => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hs⟩))

/-- The restricted machine. -/
noncomputable abbrev restrictTM (tm : FinTM2) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI : Fintype (RΓ (reach tm) tm.k₀) := by letI := tm.Γk₀Fin; exact Fintype.ofFinite _
  { K := tm.K, k₀ := tm.k₀, k₁ := tm.k₁, Γ := RΓ (reach tm), Λ := tm.Λ, main := tm.main,
    σ := tm.σ, initialState := tm.initialState,
    m := fun l => trStmt (reach tm) (tm.m l) (reach_push tm l) }

/-- Every stack alphabet of the restricted machine is finite when the output alphabet is. -/
theorem restrictTM_finite (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite ((restrictTM tm).Γ k) := by
  letI := tm.σFin
  letI := tm.ΛFin
  change Finite {x : tm.Γ k // reach tm k x}
  by_cases h0 : k = tm.k₀
  · subst h0
    letI := tm.Γk₀Fin
    exact Subtype.finite
  by_cases h1 : k = tm.k₁
  · subst h1
    exact Subtype.finite
  have hfin : (⋃ l, pushSig (tm.m l)).Finite := Set.finite_iUnion fun l => pushSig_finite _
  have : Finite (⋃ l, pushSig (tm.m l)) := hfin.to_subtype
  refine Finite.of_injective
    (fun x : {x : tm.Γ k // reach tm k x} =>
      (⟨⟨k, x.1⟩, (x.2.resolve_left h0).resolve_left h1⟩ : (⋃ l, pushSig (tm.m l)))) ?_
  intro x y hxy
  have := congrArg (fun z : (⋃ l, pushSig (tm.m l)) => z.1) hxy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Subtype.ext this

/-- The restricted machine's initial configuration projects to the original one's. -/
theorem projCfg_initList (tm : FinTM2) (L : List ((restrictTM tm).Γ (restrictTM tm).k₀)) :
    projCfg (reach tm) (initList (restrictTM tm) L) = initList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨some tm.main, tm.initialState, fun k => ((initList (restrictTM tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (initList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₀) _ _) = dite (k = tm.k₀) _ _
  by_cases hk : k = tm.k₀
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

/-- The restricted machine's halting configuration projects to the original one's. -/
theorem projCfg_haltList (tm : FinTM2) (L : List ((restrictTM tm).Γ (restrictTM tm).k₁)) :
    projCfg (reach tm) (haltList (restrictTM tm) L) = haltList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨none, tm.initialState, fun k => ((haltList (restrictTM tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨none, tm.initialState, (haltList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₁) _ _) = dite (k = tm.k₁) _ _
  by_cases hk : k = tm.k₁
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

/-- Finitization: a polynomial-time machine with a finite output alphabet can be replaced by one
whose stack alphabets are all finite, with the same time bound. -/
theorem finitize {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let tm := M.tm
  haveI : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let inA : (restrictTM tm).Γ (restrictTM tm).k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl rfl)).trans M.inputAlphabet
  let outA : (restrictTM tm).Γ (restrictTM tm).k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inr (Or.inl rfl))).trans M.outputAlphabet
  refine ⟨⟨⟨restrictTM tm, inA, outA⟩, M.time, fun a => ?_⟩, restrictTM_finite tm⟩
  have hM := M.outputsFun a
  have hin : (List.map inA.invFun (ea a)).map Subtype.val = List.map M.inputAlphabet.invFun (ea a) := by
    simp only [List.map_map]; rfl
  have hout : (List.map outA.invFun (eb (f a))).map Subtype.val =
      List.map M.outputAlphabet.invFun (eb (f a)) := by
    simp only [List.map_map]; rfl
  letI := tm.kDecidableEq
  have hiter := iterate_tr (reach tm) tm.m (reach_push tm) hM.steps (initList (restrictTM tm) (List.map inA.invFun (ea a)))
  rw [projCfg_initList, hin] at hiter
  have hev := hM.evals_in_steps
  change (flip bind (TM2.step tm.m))^[hM.steps] (some (initList tm _)) = _ at hev
  rw [hiter] at hev
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  change (flip bind (TM2.step (fun l => trStmt (reach tm) (tm.m l) (reach_push tm l))))^[hM.steps]
    (some (initList (restrictTM tm) (List.map inA.invFun (ea a)))) =
    some (haltList (restrictTM tm) (List.map outA.invFun (eb (f a))))
  have hh : Option.map (haltList tm) (some (List.map M.outputAlphabet.invFun (eb (f a)))) =
      Option.map (projCfg (reach tm)) (some (haltList (restrictTM tm) (List.map outA.invFun (eb (f a))))) := by
    change some (haltList tm _) = some (projCfg (reach tm) (haltList (restrictTM tm) _))
    rw [projCfg_haltList, hout]
    rfl
  exact Option.map_injective (projCfg_injective (reach tm)) (hev.trans hh)

end TM2Fin
