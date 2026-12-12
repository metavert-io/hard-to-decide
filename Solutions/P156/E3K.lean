/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-156324.R1 proofs.
MIT License © 2026 Metavert LLC.
-/
import OMAReductions.R_mo_156324_R1
import P156.E3

open private OMA.R_mo_156324_R1.Wire OMA.R_mo_156324_R1.Ports OMA.R_mo_156324_R1.Vertices
  OMA.R_mo_156324_R1.Loopless OMA.R_mo_156324_R1.encodeWire OMA.R_mo_156324_R1.expandedGraph
  OMA.R_mo_156324_R1.expansion OMA.R_mo_156324_R1.vertexIndex from OMAReductions.R_mo_156324_R1

/-! # Step H3: the port table and the vertex numbering of the reduction -/

namespace P156
open OMA.S_mo_156324

abbrev RWire (n : ℕ) := OMA.R_mo_156324_R1.Wire n

theorem flatMap_getElem? {α β : Type} (f : α → List β) (c : ℕ) (hc : ∀ a, (f a).length = c) (L : List α) :
    ∀ (k j : ℕ), j < c → (L.flatMap f)[k * c + j]? = L[k]?.bind (fun a => (f a)[j]?) := by
  induction L with
  | nil => intro k j _; simp
  | cons a L ih =>
    intro k j hj
    cases k with
    | zero =>
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by rw [hc]; exact hj)]
    | succ k =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hc, Nat.add_one_mul]; omega), hc,
        show (k + 1) * c + j - c = k * c + j by rw [Nat.add_one_mul]; omega]
      exact ih k j hj

/-- Port numbering: port `(i, b)` has index `2i + b`. -/
def ptE (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun p := (⟨p.val / 2, by omega⟩, decide (p.val % 2 = 1))
  invFun q := ⟨q.1.val * 2 + q.2.toNat, by have := q.1.2; have := Bool.toNat_le q.2; omega⟩
  left_inv p := by
    apply Fin.ext
    rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h] <;> omega
  right_inv q := by
    rcases q with ⟨i, b⟩
    cases b <;> simp <;> apply Fin.ext <;> simp <;> omega

theorem ptE_val (n : ℕ) (p : Fin (2 * n)) : ((ptE n p).1.val * 2 + (ptE n p).2.toNat) = p.val := by
  have := congrArg Fin.val ((ptE n).symm_apply_apply p)
  exact this

theorem ports_getElem? (n : ℕ) (p : Fin (2 * n)) :
    ((List.finRange n).flatMap (fun i => [(i, false), (i, true)]))[p.val]? = some (ptE n p) := by
  have hp := ptE_val n p
  rw [← hp, flatMap_getElem? _ 2 (fun _ => rfl) _ _ _ (by have := Bool.toNat_le (ptE n p).2; omega)]
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (ptE n p).1.2), Option.bind_some]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  cases h : (ptE n p).2 <;> simp [h]
  · exact (Prod.ext rfl h.symm)
  · exact (Prod.ext rfl h.symm)

theorem length_ports (n : ℕ) :
    ((List.finRange n).flatMap (fun i => [(i, false), (i, true)])).length = 2 * n := by
  simp [List.length_flatMap]
  omega

theorem encodeWire_getD {n : ℕ} (w : RWire n) (p q : Fin (2 * n)) :
    (OMA.R_mo_156324_R1.encodeWire w).getD (p.val * (2 * n) + q.val) false =
      decide (w (ptE n p) = ptE n q) := by
  unfold OMA.R_mo_156324_R1.encodeWire
  simp only
  rw [List.getD_eq_getElem?_getD, flatMap_getElem? _ (2 * n) (fun _ => by rw [List.length_map, length_ports]) _ _ _
    q.2, ports_getElem? n p, Option.bind_some, List.getElem?_map, ports_getElem? n q]
  rfl

theorem length_encodeWire {n : ℕ} (w : RWire n) :
    (OMA.R_mo_156324_R1.encodeWire w).length = 2 * n * (2 * n) := by
  unfold OMA.R_mo_156324_R1.encodeWire
  simp only [List.length_flatMap, List.length_map, length_ports]
  simp
  ring

theorem vertexIndex_val {n : ℕ} (a : Bool) (p : Fin n × Bool) :
    (OMA.R_mo_156324_R1.vertexIndex n (a, p)).val = (p.1.val * 2 + p.2.toNat) + 2 * n * a.toNat := by
  rcases p with ⟨i, c⟩
  cases a <;> cases c <;> simp [OMA.R_mo_156324_R1.vertexIndex, finProdFinEquiv, finTwoEquiv] <;> ring

theorem expanded_adj {n : ℕ} (w : RWire n) (x y : Bool × (Fin n × Bool)) :
    (OMA.R_mo_156324_R1.expandedGraph w).Adj (OMA.R_mo_156324_R1.vertexIndex n x)
      (OMA.R_mo_156324_R1.vertexIndex n y) ↔ (OMA.R_mo_156324_R1.expansion w).Adj x y := by
  unfold OMA.R_mo_156324_R1.expandedGraph
  constructor
  · rintro ⟨-, u', v', h, hu, hv⟩
    have hu' : u' = x := (OMA.R_mo_156324_R1.vertexIndex n).injective hu
    have hv' : v' = y := (OMA.R_mo_156324_R1.vertexIndex n).injective hv
    subst hu' hv'
    exact h
  · intro h
    exact ⟨fun he => (OMA.R_mo_156324_R1.expansion w).ne_of_adj h
      ((OMA.R_mo_156324_R1.vertexIndex n).injective he), x, y, h, rfl, rfl⟩

end P156
