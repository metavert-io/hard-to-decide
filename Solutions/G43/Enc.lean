/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.Main

/-! # The output encoding is injective; membership of the reduction's output in `yesInstances` -/

namespace G43
open OMA.S_mo_43679

theorem bits_inj {a b : ℕ} (h : a.bits = b.bits) : a = b :=
  Nat.eq_of_testBit_eq (fun i => by rw [Nat.testBit_eq_inth, Nat.testBit_eq_inth, h])

theorem rep_inj : ∀ (k l : ℕ) (u v : Bits),
    List.replicate k true ++ false :: u = List.replicate l true ++ false :: v → k = l ∧ u = v
  | 0, 0, u, v, h => by simpa using h
  | 0, l + 1, u, v, h => by simp [List.replicate_succ] at h
  | k + 1, 0, u, v, h => by simp [List.replicate_succ] at h
  | k + 1, l + 1, u, v, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := rep_inj k l u v h
    exact ⟨by omega, h2⟩

theorem frame_inj {a b x y : Bits} (h : frame a ++ x = frame b ++ y) : a = b ∧ x = y := by
  simp only [frame, List.append_assoc, List.singleton_append] at h
  obtain ⟨hl, h'⟩ := rep_inj _ _ _ _ h
  exact List.append_inj h' hl

theorem len_mat {n : ℕ} (f : Fin n → Fin n → Bool) :
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = n * n := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

theorem mat_inj : ∀ {k n : ℕ} (R R' : Fin k → List Bool), (∀ i, (R i).length = n) → (∀ i, (R' i).length = n) →
    (List.ofFn R).flatten = (List.ofFn R').flatten → R = R'
  | 0, _, R, R', _, _, _ => funext (fun i => i.elim0)
  | k + 1, n, R, R', hR, hR', h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, h1⟩ := List.append_inj h (by rw [hR, hR'])
    have := mat_inj (fun i => R i.succ) (fun i => R' i.succ) (fun i => hR _) (fun i => hR' _) h1
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

theorem encode_n {n n' : ℕ} {E : Finset (Edge n)} {E' : Finset (Edge n')} {t t' : ℕ}
    (h : encode n E t = encode n' E' t') : n = n' := by
  simp only [encode, List.append_assoc] at h
  exact bits_inj (frame_inj h).1

theorem encode_same {n : ℕ} {E E' : Finset (Edge n)} {t t' : ℕ} (h : encode n E t = encode n E' t') :
    E = E' ∧ t = t' := by
  simp only [encode, List.append_assoc] at h
  have h2 := (frame_inj h).2
  obtain ⟨hm, ht⟩ := List.append_inj h2 (by rw [len_mat, len_mat])
  have hrows := mat_inj (n := n) _ _ (fun i => by simp) (fun i => by simp) hm
  refine ⟨?_, bits_inj ht⟩
  ext ⟨i, j⟩
  have hij := congrArg (fun l => l.getD j.val false) (congrFun hrows i)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn] at hij
  simpa using hij

/-- The reduction's output is a yes-instance iff the instance is not-all-equal satisfiable. -/
theorem mem_yes (Φ : Inst) :
    encode (nc Φ * 176) (gEdges Φ) (2 * (nc Φ * 176)) ∈ yesInstances ↔ Φ.Feasible := by
  constructor
  · rintro ⟨n, E, t, hx, -, hp⟩
    have hn := encode_n hx
    subst hn
    obtain ⟨hE, ht⟩ := encode_same hx
    rw [← hE, ← ht] at hp
    exact (reduction_correct Φ).2.mp hp
  · intro hf
    exact ⟨_, _, _, rfl, (reduction_correct Φ).1, (reduction_correct Φ).2.mpr hf⟩

end G43
