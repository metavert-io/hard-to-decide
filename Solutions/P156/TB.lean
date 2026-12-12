/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
The one-line combinator lemmas below restate, under other names, helper lemmas that PaperLib's complexity files
define privately (Google DeepMind's formal-papers, Apache License 2.0; see NOTICE).
-/
import TM2Core.Digraph

/-! Polynomial-time helpers (copied from the mo-43679 development, `G43.TB`; namespace renamed). -/

namespace P156

open Computability Turing

section Comb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem qfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

theorem qsnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

theorem qconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ => b) := computableInPolyTime_const ea eb b

theorem qadd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

theorem qmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

theorem qsub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

theorem qdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

theorem qmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

theorem qle {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

theorem qlt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

theorem qeq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

theorem qgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x => (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

theorem qlen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x => (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

theorem qapp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x => f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

theorem qrep [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) (b : Bool) :
    ComputableInPolyTime ea id (fun x => List.replicate (f x) b) :=
  (hf.prodMk (qconst (eb := encodeBool) b)).comp computableInPolyTime_list_replicate

/-- Halving `g x` times. -/
theorem qshr [Finite αΓ] {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x => f x / 2 ^ g x) := by
  let step : (α × ℕ) × List Bool → List Bool := fun p => List.replicate (p.2.length / 2) true
  have hinv : ∀ x j, iterUnary step (fun x => List.replicate (f x) true) x j =
      List.replicate (f x / 2 ^ j) true := by
    intro x j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ, ih]
      simp only [step, List.length_replicate, pow_succ, Nat.div_div_eq_div_mul]
  obtain ⟨B, hB⟩ := hf.exists_output_length_poly
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    qrep (qdiv (qlen qsnd) (qconst 2)) true
  have hiter := hg.iterate_unary (qrep hf true) hstep B (fun x j _ => by
    rw [hinv]
    simp only [List.length_replicate]
    exact (Nat.div_le_self _ _).trans (by simpa [length_unaryUnit] using hB x))
  exact (qlen hiter).of_eq fun x => by simp only [hinv, List.length_replicate]

end Comb

theorem count_lt_le {s : ℕ} : ∀ {B : ℕ}, s ≤ B →
    ((List.range B).filter (fun i => decide (i < s))).length = s
  | 0, h => by simp; omega
  | B + 1, h => by
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.lt_or_ge B s with hB | hB
    · have hs : s = B + 1 := by omega
      subst hs
      rw [List.filter_eq_self.mpr (fun a ha => by simp at ha; simp; omega)]
      simp
    · rw [count_lt_le hB]
      simp; omega

/-- Boolean list equality. -/
def leq (a b : List Bool) : Bool :=
  decide (a.length = b.length) && (List.range a.length).all (fun i => a.getD i false == b.getD i false)

theorem leq_iff (a b : List Bool) : leq a b = true ↔ a = b := by
  constructor
  · intro h
    simp only [leq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    apply List.ext_getElem h.1
    intro i h1 h2
    have := h.2 i h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  · rintro rfl
    simp [leq]

section Leq
variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

theorem qleq {f g : α → List Bool} (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea encodeBool (fun x => leq (f x) (g x)) :=
  (qeq (qlen hf) (qlen hg)).and ((qlen hf).forall_lt
    ((qgetD (qfst.comp hf) qsnd).beq_bool (qgetD (qfst.comp hg) qsnd)))

end Leq

end P156
