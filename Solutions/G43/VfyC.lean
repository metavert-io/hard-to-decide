/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.VfyS

/-! # Verifier correctness, part 2: completeness -/

namespace G43
open OMA.S_mo_43679

theorem getElem?_flatMapB {β γ : Type} (B : ℕ) (hB : 0 < B) (f : β → List γ) (hf : ∀ b, (f b).length = B) :
    ∀ (L : List β) (d : ℕ), (L.flatMap f)[d]? = (L[d / B]?).bind (fun b => (f b)[d % B]?)
  | [], d => by simp
  | b :: L, d => by
    rw [List.flatMap_cons]
    by_cases hd : d < B
    · rw [List.getElem?_append_left (by rw [hf]; exact hd)]
      have h1 : d / B = 0 := Nat.div_eq_of_lt hd
      have h2 : d % B = d := Nat.mod_eq_of_lt hd
      simp [h1, h2]
    · rw [List.getElem?_append_right (by rw [hf]; omega), hf, getElem?_flatMapB B hB f hf L (d - B)]
      have h1 : d / B = (d - B) / B + 1 := by
        rw [Nat.div_eq_sub_div hB (by omega)]
      have h2 : d % B = (d - B) % B := by
        rw [Nat.mod_eq_sub_mod (by omega)]
      rw [h1, h2, List.getElem?_cons_succ]

theorem flatMap_getD (B : ℕ) (f : ℕ → List Bool) (hf : ∀ a, (f a).length = B) {N k b : ℕ} (hk : k < N)
    (hb : b < B) : ((List.range N).flatMap f).getD (k * B + b) false = (f k).getD b false := by
  rw [List.getD_eq_getElem?_getD, getElem?_flatMapB B (by omega) f hf, List.getD_eq_getElem?_getD,
    (dm hb).1, (dm hb).2, List.getElem?_eq_getElem (by simpa using hk), List.getElem_range]
  rfl

/-- The witness: block `k` (width `B`) holds `lab k` ones. -/
def wit (lab : ℕ → ℕ) (N B : ℕ) : List Bool := (List.range N).flatMap (fun k => (List.range B).map (fun b => decide (b < lab k)))

theorem wit_len (lab : ℕ → ℕ) (N B : ℕ) : (wit lab N B).length = N * B := by
  simp [wit, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

theorem wit_getD (lab : ℕ → ℕ) {N B k b : ℕ} (hk : k < N) (hb : b < B) :
    (wit lab N B).getD (k * B + b) false = decide (b < lab k) := by
  unfold wit
  rw [flatMap_getD B _ (fun a => by simp) hk hb, List.getD_eq_getElem _ false (by simpa using hb)]
  simp

/-! ### Labels from a partition -/

def pos {n : ℕ} (e : Edge n) : ℕ := e.1.val * n + e.2.val

theorem pos_inj {n : ℕ} {e e' : Edge n} (h : pos e = pos e') : e = e' := by
  unfold pos at h
  have h1 := dm (n := n) (i := e.1.val) e.2.isLt
  have h2 := dm (n := n) (i := e'.1.val) e'.2.isLt
  rw [h] at h1
  exact Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))

noncomputable def labP {n : ℕ} (parts : Finset (Finset (Edge n))) (k : ℕ) : ℕ :=
  parts.toList.findIdx (fun p => decide (∃ e ∈ p, pos e = k))

section Part
variable {n : ℕ} {E : Finset (Edge n)} {parts : Finset (Finset (Edge n))}
  (hdisj : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q) (hunion : parts.biUnion id = E)
include hdisj hunion

theorem labP_spec {e : Edge n} (he : e ∈ E) :
    ∃ h : labP parts (pos e) < parts.toList.length, e ∈ parts.toList[labP parts (pos e)] := by
  have hex : ∃ p ∈ parts.toList, decide (∃ e' ∈ p, pos e' = pos e) = true := by
    rw [← hunion] at he
    obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp he
    exact ⟨p, Finset.mem_toList.mpr hp, by simp only [decide_eq_true_eq]; exact ⟨e, hep, rfl⟩⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have hsat := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at hsat
  obtain ⟨e', he', hpos⟩ := hsat
  obtain rfl : e' = e := pos_inj hpos
  exact he'

theorem labP_iff {e : Edge n} (he : e ∈ E) (l : ℕ) (hl : l < parts.toList.length) :
    labP parts (pos e) = l ↔ e ∈ parts.toList[l] := by
  obtain ⟨hlt, hmem⟩ := labP_spec hdisj hunion he
  constructor
  · intro h
    subst h
    exact hmem
  · intro hm
    by_contra hne
    have hp1 : parts.toList[l] ∈ parts := Finset.mem_toList.mp (List.getElem_mem hl)
    have hp2 : parts.toList[labP parts (pos e)] ∈ parts := Finset.mem_toList.mp (List.getElem_mem hlt)
    have hneq : parts.toList[l] ≠ parts.toList[labP parts (pos e)] := by
      intro heq
      exact hne ((List.Nodup.getElem_inj_iff (Finset.nodup_toList parts)).mp heq).symm
    exact Finset.disjoint_left.mp (hdisj _ hp1 _ hp2 hneq) hm hmem

theorem part_sub {p : Finset (Edge n)} (hp : p ∈ parts) : p ⊆ E := by
  intro e he
  rw [← hunion]
  exact Finset.mem_biUnion.mpr ⟨p, hp, he⟩

theorem fib_lab (l : ℕ) : E.filter (fun e => labP parts (pos e) = l) = parts.toList.getD l ∅ := by
  ext e
  simp only [Finset.mem_filter]
  by_cases hl : l < parts.toList.length
  · rw [List.getD_eq_getElem _ _ hl]
    constructor
    · rintro ⟨he, h⟩
      exact (labP_iff hdisj hunion he l hl).mp h
    · intro hm
      have he := part_sub hdisj hunion (Finset.mem_toList.mp (List.getElem_mem hl)) hm
      exact ⟨he, (labP_iff hdisj hunion he l hl).mpr hm⟩
  · rw [List.getD_eq_default _ _ (by omega)]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro he h
    obtain ⟨hlt, -⟩ := labP_spec hdisj hunion he
    omega

theorem labP_lt {e : Edge n} (he : e ∈ E) : labP parts (pos e) < parts.card := by
  obtain ⟨hlt, -⟩ := labP_spec hdisj hunion he
  rwa [Finset.length_toList] at hlt

end Part

theorem sum_getD {β : Type} (g : β → ℕ) (d : β) : ∀ L : List β,
    ∑ l ∈ Finset.range L.length, g (L.getD l d) = (L.map g).sum
  | [] => by simp
  | a :: L => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD g d L]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-! ### Completeness -/

section C
variable {n : ℕ} {E : Finset (Edge n)} {t : ℕ}

theorem enc_len : (encode n E t).length = vT n + t.bits.length := by
  simp only [encode, frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    len_mat (fun i j => decide ((i, j) ∈ E))]
  unfold vT vo va
  omega

theorem enc_pre {p : ℕ} (hp : p < vo n) : (encode n E t).getD p false = (frame n.bits).getD p false := by
  unfold encode
  rw [getD_app_left (by rw [List.length_append, len_mat]; unfold vo va at hp; simp [frame]; omega),
    getD_app_left (by unfold vo va at hp; simp [frame]; omega)]

theorem enc_mat {i j : ℕ} (hi : i < n) (hj : j < n) :
    (encode n E t).getD (vo n + i * n + j) false = decide ((⟨i, hi⟩, ⟨j, hj⟩) ∈ E) := by
  have hlf : (frame n.bits).length = vo n := by simp [frame, vo, va]; omega
  have hij : i * n + j < n * n := by nlinarith
  unfold encode
  rw [getD_app_left (by rw [List.length_append, len_mat]; omega), getD_app_right (by omega), hlf,
    show vo n + i * n + j - vo n = i * n + j by omega]
  rw [mat_eq n _ (fun a b => if h : a < n ∧ b < n then decide ((⟨a, h.1⟩, ⟨b, h.2⟩) ∈ E) else false)
    (fun a b => by simp)]
  rw [List.getD_eq_getElem _ false (by simpa using hij), List.getElem_map, List.getElem_range, (dm hj).1,
    (dm hj).2, dif_pos ⟨hi, hj⟩]

theorem enc_tail (q : ℕ) : (encode n E t).getD (vT n + q) false = t.bits.getD q false := by
  have hlf : (frame n.bits ++ (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide ((i, j) ∈ E)).flatten).length
      = vT n := by
    rw [List.length_append, len_mat]; simp [frame, vT, vo, va]; omega
  unfold encode
  rw [getD_app_right (by omega), hlf, Nat.add_sub_cancel_left]

theorem bits_last (t : ℕ) (h : t ≠ 0) : t.bits.getD (t.bits.length - 1) false = true := by
  rw [Nat.size_eq_bits_len]
  have hs : 0 < t.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
  have h1 : 2 ^ (t.size - 1) ≤ t := Nat.lt_size.mp (by omega)
  have h2 : t < 2 ^ t.size := Nat.lt_size_self t
  have hpow : 2 ^ t.size = 2 * 2 ^ (t.size - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq : t / 2 ^ (t.size - 1) = 1 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      omega
    · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have htb : t.testBit (t.size - 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hq]; rfl
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at htb
  rw [List.getD_eq_getElem?_getD]
  exact htb

end C

end G43
