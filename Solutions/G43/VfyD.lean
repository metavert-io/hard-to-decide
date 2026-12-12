/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import G43.VfyC
import G43.VfyM

/-! # Verifier correctness, part 3: completeness, and membership in NP -/

namespace G43
open OMA.S_mo_43679 Computability Turing

theorem degc_eq (S : List Bool) (n v : ℕ) :
    degc S n v = ((vE S n).filter (fun e => e.1.val = v ∨ e.2.val = v)).card := by
  rw [degc, cnt_pair]
  congr 1
  ext e
  simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and, dm e.2.isLt, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]

theorem pos_lt {n : ℕ} (e : Edge n) : pos e < n * n := by
  unfold pos
  have h1 := e.1.isLt
  have h2 := e.2.isLt
  nlinarith

theorem enc_drop {n : ℕ} {E : Finset (Edge n)} {t : ℕ} : (encode n E t).drop (vT n) = t.bits := by
  unfold encode
  apply List.drop_left'
  rw [List.length_append, len_mat]; simp [frame, vT, vo, va]; omega

/-- Completeness: every YES instance `x` has a witness of length at most `(|x| + 1)²` that the verifier
accepts. -/
theorem vfy_complete {x : List Bool} (hx : x ∈ yesInstances) :
    ∃ w : List Bool, w.length ≤ 1 * (x.length + 1) ^ 2 ∧ vfy (frame x ++ w) = true := by
  obtain ⟨n, E, t, rfl, hcub, parts, h3, hdisj, hunion, hsum⟩ := hx
  have hlen := enc_len (n := n) (E := E) (t := t)
  have hT : vT n = vo n + n * n := rfl
  have hpc : parts.card ≤ n * n := by
    have h1 : E.card = parts.card * 3 := by
      have hb := Finset.card_biUnion (s := parts) (t := id) (fun p hp q hq hpq => hdisj p hp q hq hpq)
      rw [← hunion, hb, Finset.sum_congr rfl (fun p hp => show (id p).card = 3 from h3 p hp)]
      simp
    have h2 : E.card ≤ n * n := (Finset.card_le_univ E).trans (by simp)
    omega
  have hnn : n * n ≤ (encode n E t).length := by rw [hlen, hT]; omega
  refine ⟨wit (labP parts) (n * n) (n * n), ?_, ?_⟩
  · rw [wit_len]
    nlinarith
  set S := frame (encode n E t) ++ wit (labP parts) (n * n) (n * n) with hS
  have hvX : ∀ p < (encode n E t).length, vX S p = (encode n E t).getD p false := fun p hp => vX_frame _ _ hp
  have hvM : ∀ i j (hi : i < n) (hj : j < n), vM S n i j = decide ((⟨i, hi⟩, ⟨j, hj⟩) ∈ E) := by
    intro i j hi hj
    unfold vM
    have hij : i * n + j < n * n := by nlinarith
    rw [hvX _ (by omega), enc_mat hi hj]
  have hvE : vE S n = E := by
    ext e
    simp only [vE, Finset.mem_filter, Finset.mem_univ, true_and, hvM e.1.val e.2.val e.1.isLt e.2.isLt,
      decide_eq_true_eq]
  have hvlab : ∀ k < n * n, vlab S n k = labP parts k := by
    intro k hk
    unfold vlab
    have hle : labP parts k ≤ n * n := (List.findIdx_le_length).trans (by rw [Finset.length_toList]; exact hpc)
    rw [List.filter_congr (fun b hb => by
      rw [hS, vW_frame, wit_getD (labP parts) hk (List.mem_range.mp hb)])]
    exact count_lt_le hle
  have hfib : ∀ l, fib S n l = parts.toList.getD l ∅ := by
    intro l
    rw [← fib_lab hdisj hunion l]
    unfold fib
    rw [hvE]
    apply Finset.filter_congr
    intro e _
    change vlab S n (pos e) = l ↔ labP parts (pos e) = l
    rw [hvlab _ (pos_lt e)]
  have hdr : hdrOK S n = true := by
    have ha : va n = n.bits.length := rfl
    have hvo : vo n = 2 * va n + 1 := rfl
    simp only [hdrOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq,
      beq_iff_eq]
    refine ⟨⟨⟨fun i hi => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · rw [hvX _ (by omega), enc_pre (by omega), frame_getD, ← ha, if_pos hi]
    · rw [hvX _ (by omega), enc_pre (by omega), frame_getD, ← ha, if_neg (lt_irrefl _), if_pos rfl]
    · rw [hvX _ (by omega), enc_pre (by omega), frame_getD, ← ha, if_neg (by omega), if_neg (by omega),
        show va n + 1 + i - va n - 1 = i by omega]
    · rw [hS, vm_frame, hlen]; omega
  have hn : n < vm S + 1 := by rw [hS, vm_frame]; nlinarith
  simp only [vfy, List.any_eq_true, List.mem_range]
  refine ⟨n, hn, ?_⟩
  simp only [chk, Bool.and_eq_true]
  refine ⟨⟨⟨⟨hdr, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the threshold bits end with a one
    simp only [tailOK, Bool.or_eq_true, decide_eq_true_eq]
    rw [hS, vm_frame, hlen]
    by_cases ht0 : t = 0
    · left; subst ht0; simp
    · right
      have hbl : 1 ≤ t.bits.length := by
        rw [Nat.size_eq_bits_len]; exact Nat.size_pos.mpr (Nat.pos_of_ne_zero ht0)
      rw [← hS, hvX _ (by omega), show vT n + t.bits.length - 1 = vT n + (t.bits.length - 1) by omega,
        enc_tail, bits_last t ht0]
  · -- cubic
    simp only [cubOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨fun i hi j hj => ?_, fun v hv => ?_⟩
    · rw [hvM i j hi hj]
      by_cases hm : ((⟨i, hi⟩ : Fin n), (⟨j, hj⟩ : Fin n)) ∈ E
      · right; exact Fin.mk_lt_mk.mp (hcub.1 _ hm)
      · left; exact decide_eq_false hm
    · rw [degc_eq, hvE, ← hcub.2 ⟨v, hv⟩]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro e _
      simp only [Fin.ext_iff]
  · -- label classes
    simp only [fibOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    intro l _
    rw [fibc_card, hfib l]
    by_cases hl' : l < parts.toList.length
    · right; rw [List.getD_eq_getElem _ _ hl']; exact h3 _ (Finset.mem_toList.mp (List.getElem_mem hl'))
    · left; rw [List.getD_eq_default _ _ (by omega)]; rfl
  · -- threshold
    have hvs : vsum S n ≤ t := by
      rw [vsum_eq]
      simp only [hfib]
      have hL : parts.toList.length ≤ n * n + 1 := by rw [Finset.length_toList]; omega
      rw [← Finset.sum_range_add_sum_Ico _ hL, sum_getD (fun p => (incidentVertices p).card) ∅ parts.toList,
        Finset.sum_map_toList]
      have hz : ∑ l ∈ Finset.Ico parts.toList.length (n * n + 1),
          (incidentVertices (parts.toList.getD l ∅)).card = 0 := by
        apply Finset.sum_eq_zero
        intro l hl
        rw [Finset.mem_Ico] at hl
        rw [List.getD_eq_default _ _ hl.1]
        simp [incidentVertices]
      rw [hz, add_zero]
      exact hsum
    simp only [thrOK, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro t' ht' hleq
    rw [leq_iff, vrest_frame hdr, enc_drop] at hleq
    have := bits_inj hleq
    omega

/-- Membership in NP, in the statement's form. -/
theorem inNP_yes : inNP yesInstances := by
  refine ⟨fun p => vfy (frame p.1 ++ p.2), 1, 2, ?_, fun x => ⟨fun hx => vfy_complete hx,
    fun ⟨w, _, hw⟩ => vfy_sound hw⟩⟩
  have hE : ComputableInPolyTime (fun p : Bits × Bits => frame p.1 ++ p.2) (id : List Bool → List Bool)
      (fun p : Bits × Bits => frame p.1 ++ p.2) :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ => rfl
  exact hE.comp cvfy

end G43
