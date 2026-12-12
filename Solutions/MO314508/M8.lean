/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-314508 proof.
MIT License © 2026 Metavert LLC.
-/
import MO314508.M7

/-!
# mo-314508, part 8: completeness of the verifier
-/

namespace MO314508

open Computability Turing SimpleGraph

theorem decode3 {n c r v : ℕ} (hn : 0 < n) (hr : r < n) (hv : v < n) :
    ((c * n + r) * n + v) / (n * n) = c ∧ ((c * n + r) * n + v) / n % n = r ∧
      ((c * n + r) * n + v) % n = v := by
  have h1 : ((c * n + r) * n + v) / n = c * n + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.div_div_eq_div_mul, h1, Nat.add_comm, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt hr, Nat.zero_add]
  · rw [h1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

theorem checks_of_cyc {S : List Bool} {n ℓ c : ℕ} (G : SimpleGraph (Fin n)) (gc : ℕ → ℕ)
    (hn : vn S = n) (hℓ : vL S + c = ℓ)
    (hX : ∀ a b : Fin n, vX S a.1 b.1 = true ↔ G.Adj a b)
    (hY : ∀ r v, r < n → v < n → (vY S c r v = true ↔ gc r = v)) (hℓn : ℓ ≤ n)
    (hlt : ∀ r, r < ℓ → gc r < n)
    (hinj : ∀ r r', r < ℓ → r' < ℓ → gc r = gc r' → r = r')
    (hadj : ∀ r (hr : r < ℓ), G.Adj ⟨gc r, hlt r hr⟩
      ⟨gc ((r + 1) % ℓ), hlt _ (Nat.mod_lt _ (by omega))⟩) :
    rowsOK S c = true ∧ injOK S c = true ∧ adjOK S c = true := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rowsOK, List.all_eq_true, List.any_eq_true, List.mem_range, hn, hℓ]
    intro r hr
    exact ⟨gc r, hlt r hr, (hY r (gc r) (by omega) (hlt r hr)).mpr rfl⟩
  · simp only [injOK, List.all_eq_true, List.mem_range, hn, hℓ]
    intro r hr r' hr' v hv
    cases h1 : vY S c r v
    · simp
    cases h2 : vY S c r' v
    · simp
    have e1 := (hY r v (by omega) hv).mp h1
    have e2 := (hY r' v (by omega) hv).mp h2
    have := hinj r r' hr hr' (e1.trans e2.symm)
    simp [this]
  · simp only [adjOK, List.all_eq_true, List.mem_range, hn, hℓ]
    intro r hr a ha b hb
    cases h1 : vY S c r a
    · simp
    cases h2 : vY S c ((r + 1) % ℓ) b
    · simp
    have e1 := (hY r a (by omega) ha).mp h1
    have e2 := (hY _ b (by have := Nat.mod_lt (r + 1) (show ℓ > 0 by omega); omega) hb).mp h2
    have hA := hadj r hr
    have hx : vX S a b = true := by
      rw [show a = (⟨gc r, hlt r hr⟩ : Fin n).1 from e1.symm,
        show b = (⟨gc ((r + 1) % ℓ), hlt _ (Nat.mod_lt _ (by omega))⟩ : Fin n).1 from e2.symm]
      exact (hX _ _).mpr hA
    simp [hx]

/-- Completeness of the verifier: a witness of length `3|x|` exists. -/
theorem vfy_complete {x : List Bool} (h : OMA.S_mo_314508.NearlyEqualCyclePair x) :
    ∃ w : List Bool, w.length = 3 * x.length ∧ vfy (OMA.S_mo_314508.encodePair (x, w)) = true := by
  obtain ⟨n, G, hx, hhas⟩ := h
  rw [has_iff] at hhas
  obtain ⟨L, hL, h1, h2⟩ := hhas
  haveI : NeZero L := ⟨by omega⟩
  haveI : NeZero (L + 1) := ⟨by omega⟩
  obtain ⟨F₁, hF₁, hadj₁⟩ := cyclic_of_isContained (by omega) h1
  obtain ⟨F₂, hF₂, hadj₂⟩ := cyclic_of_isContained (by omega) h2
  have hLn : L + 1 ≤ n := by simpa using Fintype.card_le_of_injective F₂ hF₂
  have hpos : 0 < n := by omega
  have hp : x.length = n * n := by rw [← hx, length_encodeGraph]
  let g : ℕ → ℕ → ℕ := fun c r =>
    if c = 0 then (if h : r < L then (F₁ ⟨r, h⟩).1 else n)
    else (if h : r < L + 1 then (F₂ ⟨r, h⟩).1 else n)
  let wb : ℕ → Bool := fun t =>
    if t < n then decide (t < L) else decide (g ((t - n) / (n * n)) ((t - n) / n % n) = (t - n) % n)
  let w := (List.range (3 * (n * n))).map wb
  have hwlen : w.length = 3 * (n * n) := by simp [w]
  refine ⟨w, by rw [hwlen, hp], ?_⟩
  set S := OMA.S_mo_314508.encodePair (x, w) with hSdef
  have hlenS : S.length = 5 * (n * n) + 1 := by rw [hSdef, pair_len, hwlen, hp]; ring
  have hm : vm S = x.length := by
    unfold vm; rw [hlenS, hp]; omega
  have hn : vn S = n := by unfold vn; rw [hm, hp, Nat.sqrt_eq]
  have hW : ∀ t, t < 3 * (n * n) → vW S t = wb t := fun t ht => by
    rw [vW_pair t hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hwlen]; exact ht)]
    simp [w]
  have hX : ∀ a b : Fin n, vX S a.1 b.1 = true ↔ G.Adj a b := by
    intro a b
    have hab : a.1 * n + b.1 < n * n := by nlinarith [a.2, b.2]
    rw [vX_pair hm (by rw [hn, hp]; exact hab), hn, ← hx, encodeGraph_eq]
    exact Digraph.encodeFinDigraph_getD_eq_true_iff (asDigraph G) a b
  have hY : ∀ c r v, c ≤ 1 → r < n → v < n → (vY S c r v = true ↔ g c r = v) := by
    intro c r v hc hr hv
    unfold vY
    rw [hn]
    have hidx : n + (c * n + r) * n + v < 3 * (n * n) := by nlinarith
    rw [hW _ hidx]
    obtain ⟨d1, d2, d3⟩ := decode3 (c := c) hpos hr hv
    simp only [wb, show ¬ (n + (c * n + r) * n + v < n) by omega, if_false,
      show n + (c * n + r) * n + v - n = (c * n + r) * n + v by omega, d1, d2, d3, decide_eq_true_eq]
  have hL' : vL S = L := by
    unfold vL
    rw [hn]
    have : (List.range n).filter (fun t => vW S t) = (List.range n).filter (fun t => decide (t < L)) := by
      apply List.filter_congr
      intro t ht
      rw [List.mem_range] at ht
      rw [hW t (by nlinarith)]
      simp [wb, ht]
    rw [this, count_lt_range]
    omega
  have hg0 : ∀ r (hr : r < L), g 0 r = (F₁ ⟨r, hr⟩).1 := fun r hr => by
    show (if (0 : ℕ) = 0 then _ else _) = _
    rw [if_pos rfl, dif_pos hr]
  have hg1 : ∀ r (hr : r < L + 1), g 1 r = (F₂ ⟨r, hr⟩).1 := fun r hr => by
    show (if (1 : ℕ) = 0 then _ else _) = _
    rw [if_neg (by omega), dif_pos hr]
  -- the checks
  have hhead : headOK S = true := by
    simp only [headOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true']
    refine ⟨⟨⟨by rw [hlenS, hm, hp], fun i hi => ?_⟩, ?_⟩, by rw [hn, hm, hp]⟩
    · rw [hm] at hi; exact pair_one x w hi
    · rw [hm]; exact pair_zero x w
  have hgraph : graphOK S = true := by
    simp only [graphOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true']
    rw [hn]
    intro a ha
    refine ⟨fun b hb => ?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      rw [hX ⟨a, ha⟩ ⟨b, hb⟩, hX ⟨b, hb⟩ ⟨a, ha⟩]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · cases hv : vX S a a
      · rfl
      · exact absurd ((hX ⟨a, ha⟩ ⟨a, ha⟩).mp hv) (G.loopless.irrefl _)
  have hlen : lenOK S = true := by
    simp only [lenOK, Bool.and_eq_true, decide_eq_true_eq, hL', hn]
    exact ⟨hL, hLn⟩
  have hstepF : ∀ {M : ℕ} [NeZero M] (i : ℕ) (hi : i < M),
      ((⟨i, hi⟩ : Fin M) + 1) = ⟨(i + 1) % M, Nat.mod_lt _ (by omega)⟩ := by
    intro M _ i hi
    ext
    rw [Fin.val_add]
    rcases Nat.lt_or_ge 1 M with hM | hM
    · rw [fin_one_val hM]
    · have : M = 1 := by omega
      subst this; simp
  have c0 := checks_of_cyc (S := S) (c := 0) (ℓ := L) G (g 0) hn (by rw [hL', Nat.add_zero]) hX
    (fun r v hr hv => hY 0 r v (by omega) hr hv) (by omega)
    (fun r hr => by rw [hg0 r hr]; exact (F₁ _).2)
    (fun r r' hr hr' h => by
      rw [hg0 r hr, hg0 r' hr'] at h
      have := hF₁ (Fin.ext h)
      exact congrArg Fin.val this)
    (fun r hr => by
      have hA := hadj₁ ⟨r, hr⟩
      rw [hstepF r hr] at hA
      have e1 : (⟨g 0 r, by rw [hg0 r hr]; exact (F₁ _).2⟩ : Fin n) = F₁ ⟨r, hr⟩ := Fin.ext (hg0 r hr)
      have e2 : (⟨g 0 ((r + 1) % L), by rw [hg0 _ (Nat.mod_lt _ (by omega))]; exact (F₁ _).2⟩ : Fin n) =
          F₁ ⟨(r + 1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (hg0 _ _)
      rw [e1, e2]; exact hA)
  have c1 := checks_of_cyc (S := S) (c := 1) (ℓ := L + 1) G (g 1) hn (by rw [hL']) hX
    (fun r v hr hv => hY 1 r v (le_refl 1) hr hv) (by omega)
    (fun r hr => by rw [hg1 r hr]; exact (F₂ _).2)
    (fun r r' hr hr' h => by
      rw [hg1 r hr, hg1 r' hr'] at h
      have := hF₂ (Fin.ext h)
      exact congrArg Fin.val this)
    (fun r hr => by
      have hA := hadj₂ ⟨r, hr⟩
      rw [hstepF r hr] at hA
      have e1 : (⟨g 1 r, by rw [hg1 r hr]; exact (F₂ _).2⟩ : Fin n) = F₂ ⟨r, hr⟩ := Fin.ext (hg1 r hr)
      have e2 : (⟨g 1 ((r + 1) % (L + 1)), by rw [hg1 _ (Nat.mod_lt _ (by omega))]; exact (F₂ _).2⟩ : Fin n) =
          F₂ ⟨(r + 1) % (L + 1), Nat.mod_lt _ (by omega)⟩ := Fin.ext (hg1 _ _)
      rw [e1, e2]; exact hA)
  simp only [vfy, hhead, hgraph, hlen, c0.1, c0.2.1, c0.2.2, c1.1, c1.2.1, c1.2.2, Bool.and_self]

end MO314508
