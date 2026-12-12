/-
Part of Hard to Decide (https://github.com/metavert-io/hard-to-decide): development sources of the mo-43679 proof.
MIT License © 2026 Metavert LLC.
-/
import OMAStatements.S_mo_43679

/-!
# Port graphs and the orientation CSP (generic part of the mo-43679 reduction)

A cubic graph is given by three ports per vertex. A labelling of the half-edges by `O` (out), `I` (in) and
`M` (middle of a path) is *good* when the two halves of every edge carry `O/I` or `M/M`, and every vertex sees
`OOO`, `III` or `O,I,M` in some order. For triangle-free cubic graphs, good labellings correspond to edge
partitions into claws and paths on three edges, i.e. to partitions into triples of total order `2N`.
-/

namespace G43
open OMA.S_mo_43679

inductive Lab | O | I | M
  deriving DecidableEq, Repr

instance : Fintype Lab := ⟨{.O, .I, .M}, by intro x; cases x <;> simp⟩

def Lab.flip : Lab → Lab
  | .O => .I
  | .I => .O
  | .M => .M

@[simp] theorem Lab.flip_flip (a : Lab) : a.flip.flip = a := by cases a <;> rfl

def cnt (x a b c : Lab) : ℕ := (if a = x then 1 else 0) + (if b = x then 1 else 0) + (if c = x then 1 else 0)

/-- The allowed vertex patterns. -/
def okv (a b c : Lab) : Prop :=
  cnt .O a b c = 3 ∨ cnt .I a b c = 3 ∨ (cnt .O a b c = 1 ∧ cnt .I a b c = 1 ∧ cnt .M a b c = 1)

instance (a b c : Lab) : Decidable (okv a b c) := by unfold okv; infer_instance

/-- A triangle-free cubic graph given by ports: `nb v k` is the neighbour of `v` through port `k`, which
sees `v` through its port `rp v k`; no loops (`irr`), no repeated neighbours (`inj`), no triangles (`tf`). -/
structure PG (V : Type) where
  nb : V → Fin 3 → V
  rp : V → Fin 3 → Fin 3
  nb_rp : ∀ v k, nb (nb v k) (rp v k) = v
  inj : ∀ v, Function.Injective (nb v)
  irr : ∀ v k, nb v k ≠ v
  tf : ∀ v k k1 k2, nb (nb v k) k1 ≠ nb v k2

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ}

namespace PG

/-- A good labelling of the half-edges: the two halves of every edge carry `O/I` or `M/M`, and every
vertex sees `OOO`, `III` or `O, I, M` (`okv`). -/
def Good (G : PG V) (l : V → Fin 3 → Lab) : Prop :=
  (∀ v k, l (G.nb v k) (G.rp v k) = (l v k).flip) ∧ ∀ v, okv (l v 0) (l v 1) (l v 2)

def edges (G : PG V) (e : V ≃ Fin N) : Finset (Edge N) :=
  Finset.univ.filter (fun x => x.1 < x.2 ∧ ∃ k, e (G.nb (e.symm x.1) k) = x.2)

theorem rp_rp (G : PG V) (v : V) (k : Fin 3) : G.rp (G.nb v k) (G.rp v k) = k := by
  apply G.inj v
  have h := G.nb_rp (G.nb v k) (G.rp v k)
  rw [G.nb_rp v k] at h
  exact h

/-- The edge of a half-edge, smaller endpoint first. -/
def he (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) : Edge N :=
  if e v < e (G.nb v k) then (e v, e (G.nb v k)) else (e (G.nb v k), e v)

theorem adj_symm (G : PG V) (e : V ≃ Fin N) (v w : V) (h : ∃ k, G.nb v k = w) : ∃ k, G.nb w k = v := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨G.rp v k, G.nb_rp v k⟩

theorem he_mem (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) : G.he e v k ∈ G.edges e := by
  have hne : e v ≠ e (G.nb v k) := fun h => G.irr v k (e.injective h).symm
  unfold he edges
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact ⟨h, k, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne), G.rp v k, by rw [G.nb_rp]⟩

theorem he_flip (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) :
    G.he e (G.nb v k) (G.rp v k) = G.he e v k := by
  have hne : e v ≠ e (G.nb v k) := fun h => G.irr v k (e.injective h).symm
  unfold he
  rw [G.nb_rp]
  split_ifs with h1 h2 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · rfl
  · rfl
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) hne

theorem mem_edges (G : PG V) (e : V ≃ Fin N) (x : Edge N) :
    x ∈ G.edges e ↔ ∃ v k, G.he e v k = x ∧ e v < e (G.nb v k) := by
  constructor
  · intro hx
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨hlt, k, hk⟩ := hx
    refine ⟨e.symm x.1, k, ?_, ?_⟩
    · unfold he
      simp only [Equiv.apply_symm_apply, hk, hlt, if_true]
    · simp only [Equiv.apply_symm_apply, hk, hlt]
  · rintro ⟨v, k, rfl, -⟩
    exact G.he_mem e v k

theorem he_fst_lt (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) : (G.he e v k).1 < (G.he e v k).2 := by
  have h := G.he_mem e v k
  simp only [edges, Finset.mem_filter] at h
  exact h.2.1

/-- The endpoints of `he v k`. -/
theorem he_ends (G : PG V) (e : V ≃ Fin N) (v : V) (k : Fin 3) (a : Fin N) :
    ((G.he e v k).1 = a ∨ (G.he e v k).2 = a) ↔ (e v = a ∨ e (G.nb v k) = a) := by
  unfold he
  split_ifs <;> simp only [] <;> tauto

/-- Two half-edges give the same edge iff they are equal or opposite. -/
theorem he_eq_iff (G : PG V) (e : V ≃ Fin N) (v w : V) (k j : Fin 3) :
    G.he e v k = G.he e w j ↔ (w = v ∧ j = k) ∨ (w = G.nb v k ∧ j = G.rp v k) := by
  constructor
  · intro h
    have key : (e v = e w ∧ e (G.nb v k) = e (G.nb w j)) ∨ (e v = e (G.nb w j) ∧ e (G.nb v k) = e w) := by
      unfold he at h
      split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h <;> tauto
    rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv := e.injective h1
      subst hv
      exact Or.inl ⟨rfl, (G.inj v (e.injective h2)).symm⟩
    · have hw : w = G.nb v k := (e.injective h2).symm
      subst hw
      refine Or.inr ⟨rfl, ?_⟩
      apply G.inj (G.nb v k)
      rw [G.nb_rp]
      exact (e.injective h1).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (G.he_flip e v k).symm

/-- The three edges at `e v`. -/
theorem mem3 {α : Type} [DecidableEq α] (f : Fin 3 → α) (j : Fin 3) : f j ∈ ({f 0, f 1, f 2} : Finset α) := by
  fin_cases j <;> simp

theorem edges_at (G : PG V) (e : V ≃ Fin N) (v : V) :
    (G.edges e).filter (fun x => x.1 = e v ∨ x.2 = e v) =
      {G.he e v 0, G.he e v 1, G.he e v 2} := by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hv⟩
    obtain ⟨w, j, rfl, -⟩ := (G.mem_edges e x).mp hx
    rcases (G.he_ends e w j (e v)).mp hv with h | h
    · rw [e.injective h]
      exact mem3 (G.he e v) j
    · rw [← G.he_flip e w j, e.injective h]
      exact mem3 (G.he e v) _
  · intro hx
    have : ∃ i, x = G.he e v i := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> exact ⟨_, h⟩
    obtain ⟨i, rfl⟩ := this
    exact ⟨G.he_mem e v i, (G.he_ends e v i (e v)).mpr (Or.inl rfl)⟩

theorem he_inj (G : PG V) (e : V ≃ Fin N) (v : V) : Function.Injective (G.he e v) := by
  intro k j h
  rcases (G.he_eq_iff e v v k j).mp h with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1.symm
  · exact absurd h1.symm (G.irr v k)

/-- The edge set of a port graph is cubic in the statement's sense. -/
theorem cubic_edges (G : PG V) (e : V ≃ Fin N) : cubic (G.edges e) := by
  refine ⟨fun x hx => ?_, fun a => ?_⟩
  · simp only [edges, Finset.mem_filter] at hx
    exact hx.2.1
  · have := G.edges_at e (e.symm a)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]
    have h01 : G.he e (e.symm a) 0 ≠ G.he e (e.symm a) 1 := fun h => by
      have := G.he_inj e _ h; exact absurd this (by decide)
    have h02 : G.he e (e.symm a) 0 ≠ G.he e (e.symm a) 2 := fun h => by
      have := G.he_inj e _ h; exact absurd this (by decide)
    have h12 : G.he e (e.symm a) 1 ≠ G.he e (e.symm a) 2 := fun h => by
      have := G.he_inj e _ h; exact absurd this (by decide)
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

/-- Handshake: `2 |E| = 3 N`. -/
theorem two_card_edges (G : PG V) (e : V ≃ Fin N) : 2 * (G.edges e).card = 3 * N := by
  have hV : Fintype.card V = N := by simpa using Fintype.card_congr e
  have h1 : (Finset.univ : Finset (V × Fin 3)).card = 3 * N := by
    simp [Finset.card_univ, Fintype.card_prod, hV, mul_comm]
  have hmap : ((Finset.univ : Finset (V × Fin 3)) : Set (V × Fin 3)).MapsTo (fun p => G.he e p.1 p.2)
      (G.edges e) := fun p _ => G.he_mem e p.1 p.2
  rw [Finset.card_eq_sum_card_fiberwise hmap] at h1
  have hfib : ∀ x ∈ G.edges e,
      (Finset.univ.filter (fun p : V × Fin 3 => G.he e p.1 p.2 = x)).card = 2 := by
    intro x hx
    obtain ⟨v, k, rfl, -⟩ := (G.mem_edges e x).mp hx
    have : Finset.univ.filter (fun p : V × Fin 3 => G.he e p.1 p.2 = G.he e v k) =
        {(v, k), (G.nb v k, G.rp v k)} := by
      ext ⟨w, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq]
      rw [eq_comm, G.he_eq_iff]
    rw [this, Finset.card_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    exact G.irr v k h.1.symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at h1
  linarith

/-! ## Good labelling → partition -/

def oP (a b c : Lab) : Fin 3 := if a = .O then 0 else if b = .O then 1 else 2
def mP (a b c : Lab) : Fin 3 := if a = .M then 0 else if b = .M then 1 else 2
def tri (a b c : Lab) : Fin 3 → Lab := ![a, b, c]

theorem vfM : ∀ a b c : Lab, okv a b c → ∀ k : Fin 3, tri a b c k = .M →
    oP a b c ≠ k ∧ tri a b c (oP a b c) = .O ∧ mP a b c = k := by decide

theorem vfO : ∀ a b c : Lab, okv a b c → ∀ k : Fin 3, tri a b c k = .O → ¬ (a = .O ∧ b = .O ∧ c = .O) →
    mP a b c ≠ k ∧ tri a b c (mP a b c) = .M ∧ oP a b c = k := by decide

theorem tri_eq (f : Fin 3 → Lab) (k : Fin 3) : tri (f 0) (f 1) (f 2) k = f k := by fin_cases k <;> rfl

theorem mem_iv (p : Finset (Edge N)) (a : Fin N) : a ∈ incidentVertices p ↔ ∃ x ∈ p, x.1 = a ∨ x.2 = a := by
  simp only [incidentVertices, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr rfl⟩
  · rintro ⟨x, hx, h | h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr ⟨x, hx, h⟩

theorem card4 {α : Type} [DecidableEq α] {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c)
    (h5 : b ≠ d) (h6 : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]), Finset.card_insert_of_notMem (by simp [h4, h5]),
    Finset.card_pair h6]

theorem card3 {α : Type} [DecidableEq α] {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h4 : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h4]

section Part
variable (G : PG V) (e : V ≃ Fin N) (l : V → Fin 3 → Lab)

def outP (v : V) : Fin 3 := oP (l v 0) (l v 1) (l v 2)
def midP (v : V) : Fin 3 := mP (l v 0) (l v 1) (l v 2)
def isSrc (v : V) : Prop := l v 0 = .O ∧ l v 1 = .O ∧ l v 2 = .O
instance (v : V) : Decidable (isSrc l v) := by unfold isSrc; infer_instance

def star (v : V) : Finset (Edge N) := {G.he e v 0, G.he e v 1, G.he e v 2}
def p4 (v : V) (k : Fin 3) : Finset (Edge N) :=
  {G.he e v k, G.he e v (outP l v), G.he e (G.nb v k) (outP l (G.nb v k))}

/-- The part containing the edge of half-edge `(v, k)`. -/
def part (v : V) (k : Fin 3) : Finset (Edge N) :=
  match l v k with
  | .M => p4 G e l v k
  | .O => if isSrc l v then star G e v else p4 G e l v (midP l v)
  | .I => if isSrc l (G.nb v k) then star G e (G.nb v k) else p4 G e l (G.nb v k) (midP l (G.nb v k))

variable {G e l}

theorem part_M {v : V} {k : Fin 3} (h : l v k = .M) : part G e l v k = p4 G e l v k := by
  simp only [part, h]

theorem part_O {v : V} {k : Fin 3} (h : l v k = .O) :
    part G e l v k = if isSrc l v then star G e v else p4 G e l v (midP l v) := by
  simp only [part, h]

theorem star_props {u : V} :
    star G e u ⊆ G.edges e ∧ (star G e u).card = 3 ∧ (incidentVertices (star G e u)).card = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [star, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact G.he_mem e _ _
  · unfold star
    exact card3 (fun h => absurd (G.he_inj e u h) (by decide)) (fun h => absurd (G.he_inj e u h) (by decide))
      (fun h => absurd (G.he_inj e u h) (by decide))
  · have hiv : incidentVertices (star G e u) = {e u, e (G.nb u 0), e (G.nb u 1), e (G.nb u 2)} := by
      ext a
      rw [mem_iv]
      simp only [star, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, G.he_ends]
      constructor
      · rintro ((h | h) | (h | h) | (h | h)) <;> simp [← h]
      · rintro (h | h | h | h) <;> simp [h]
    rw [hiv]
    have i01 : G.nb u 0 ≠ G.nb u 1 := fun h => absurd (G.inj u h) (by decide)
    have i02 : G.nb u 0 ≠ G.nb u 2 := fun h => absurd (G.inj u h) (by decide)
    have i12 : G.nb u 1 ≠ G.nb u 2 := fun h => absurd (G.inj u h) (by decide)
    exact card4 (fun h => G.irr u 0 (e.injective h).symm) (fun h => G.irr u 1 (e.injective h).symm)
      (fun h => G.irr u 2 (e.injective h).symm) (fun h => i01 (e.injective h)) (fun h => i02 (e.injective h))
      (fun h => i12 (e.injective h))

variable (hl : G.Good l)
include hl

theorem atM {v : V} {k : Fin 3} (h : l v k = .M) :
    outP l v ≠ k ∧ l v (outP l v) = .O ∧ midP l v = k := by
  have := vfM _ _ _ (hl.2 v) k (by rw [tri_eq]; exact h)
  rw [tri_eq] at this
  exact this

theorem atO {v : V} {k : Fin 3} (h : l v k = .O) (hs : ¬ isSrc l v) :
    midP l v ≠ k ∧ l v (midP l v) = .M ∧ outP l v = k := by
  have := vfO _ _ _ (hl.2 v) k (by rw [tri_eq]; exact h) hs
  rw [tri_eq] at this
  exact this

theorem src_all {v : V} (hs : isSrc l v) (k : Fin 3) : l v k = .O := by
  obtain ⟨h0, h1, h2⟩ := hs
  fin_cases k <;> assumption

theorem not_src_of_M {v : V} {k : Fin 3} (h : l v k = .M) : ¬ isSrc l v := fun hs => by
  rw [src_all hl hs k] at h; exact absurd h (by decide)

/-- Every part is a claw at a source or a path around an `M` edge. -/
theorem part_shape (v : V) (k : Fin 3) :
    ∃ u, (isSrc l u ∧ part G e l v k = star G e u) ∨ (∃ m, l u m = .M ∧ part G e l v k = p4 G e l u m) := by
  unfold part
  split
  · next h => exact ⟨v, Or.inr ⟨k, h, rfl⟩⟩
  · next h =>
    split_ifs with hs
    · exact ⟨v, Or.inl ⟨hs, rfl⟩⟩
    · exact ⟨v, Or.inr ⟨midP l v, (atO hl h hs).2.1, rfl⟩⟩
  · next h =>
    split_ifs with hs
    · exact ⟨G.nb v k, Or.inl ⟨hs, rfl⟩⟩
    · have hO : l (G.nb v k) (G.rp v k) = .O := by rw [hl.1 v k, h]; rfl
      exact ⟨G.nb v k, Or.inr ⟨midP l (G.nb v k), (atO hl hO hs).2.1, rfl⟩⟩

theorem p4_symm {u : V} {m : Fin 3} (h : l u m = .M) :
    p4 G e l (G.nb u m) (G.rp u m) = p4 G e l u m := by
  unfold p4
  rw [G.he_flip, G.nb_rp]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem part_mem (v : V) (k : Fin 3) : G.he e v k ∈ part G e l v k := by
  unfold part
  split
  · next h => simp [p4]
  · next h =>
    split_ifs with hs
    · exact mem3 (G.he e v) k
    · simp only [p4, (atO hl h hs).2.2, Finset.mem_insert, Finset.mem_singleton]
      tauto
  · next h =>
    have hO : l (G.nb v k) (G.rp v k) = .O := by rw [hl.1 v k, h]; rfl
    split_ifs with hs
    · rw [← G.he_flip e v k]
      exact mem3 (G.he e (G.nb v k)) (G.rp v k)
    · rw [← G.he_flip e v k]
      simp only [p4, (atO hl hO hs).2.2, Finset.mem_insert, Finset.mem_singleton]
      tauto

theorem p4_props {u : V} {m : Fin 3} (h : l u m = .M) :
    p4 G e l u m ⊆ G.edges e ∧ (p4 G e l u m).card = 3 ∧ (incidentVertices (p4 G e l u m)).card = 4 := by
  obtain ⟨hu1, hu2, -⟩ := atM hl h
  have hw : l (G.nb u m) (G.rp u m) = .M := by rw [hl.1 u m, h]; rfl
  obtain ⟨hw1, hw2, -⟩ := atM hl hw
  set w := G.nb u m with hwdef
  set y := G.nb u (outP l u) with hydef
  set z := G.nb w (outP l w) with hzdef
  have uw : u ≠ w := fun h' => G.irr u m h'.symm
  have uy : u ≠ y := fun h' => G.irr u _ h'.symm
  have wy : w ≠ y := fun h' => hu1 (G.inj u h').symm
  have wz : w ≠ z := fun h' => G.irr w _ h'.symm
  have uz : u ≠ z := by
    intro h'
    apply hw1
    apply G.inj w
    rw [← hzdef, ← h', hwdef, G.nb_rp]
  have yz : y ≠ z := fun h' => G.tf u m (outP l w) (outP l u) (by rw [← hwdef, ← hzdef, ← hydef, h'])
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [p4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact G.he_mem e _ _
  · unfold p4
    refine card3 ?_ ?_ ?_
    · intro h'; exact hu1 (G.he_inj e u h').symm
    · intro h'
      rcases (G.he_eq_iff e u w m (outP l w)).mp h' with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact uw h1.symm
      · exact hw1 h2
    · intro h'
      rcases (G.he_eq_iff e u w (outP l u) (outP l w)).mp h' with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact uw h1.symm
      · exact wy h1
  · have hiv : incidentVertices (p4 G e l u m) = {e u, e w, e y, e z} := by
      ext a
      rw [mem_iv]
      simp only [p4, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, G.he_ends,
        ← hwdef, ← hydef, ← hzdef]
      constructor
      · rintro ((h | h) | (h | h) | (h | h)) <;> simp [← h]
      · rintro (h | h | h | h) <;> simp [h]
    rw [hiv]
    exact card4 (fun h => uw (e.injective h)) (fun h => uy (e.injective h)) (fun h => uz (e.injective h))
      (fun h => wy (e.injective h)) (fun h => wz (e.injective h)) (fun h => yz (e.injective h))

theorem part_props (v : V) (k : Fin 3) :
    part G e l v k ⊆ G.edges e ∧ (part G e l v k).card = 3 ∧ (incidentVertices (part G e l v k)).card = 4 := by
  obtain ⟨u, ⟨-, hp⟩ | ⟨m, hm, hp⟩⟩ := part_shape hl v k
  · rw [hp]; exact star_props
  · rw [hp]; exact p4_props hl hm

theorem part_I {v : V} {k : Fin 3} (h : l v k = .I) : part G e l v k = part G e l (G.nb v k) (G.rp v k) := by
  have hO : l (G.nb v k) (G.rp v k) = .O := by rw [hl.1 v k, h]; rfl
  rw [part_O hO]
  simp only [part, h]

theorem part_flip (x : V) (i : Fin 3) : part G e l (G.nb x i) (G.rp x i) = part G e l x i := by
  cases hx : l x i with
  | O =>
    have hI : l (G.nb x i) (G.rp x i) = .I := by rw [hl.1 x i, hx]; rfl
    rw [part_I hl hI, G.nb_rp, G.rp_rp]
  | I => exact (part_I hl hx).symm
  | M =>
    have hM : l (G.nb x i) (G.rp x i) = .M := by rw [hl.1 x i, hx]; rfl
    rw [part_M hM, part_M hx, p4_symm hl hx]

theorem part_he {x w : V} {i j : Fin 3} (h : G.he e w j = G.he e x i) : part G e l w j = part G e l x i := by
  rcases (G.he_eq_iff e x w i j).mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact part_flip hl x i

/-- Consistency: the part of any half-edge of an edge of a part is that part. -/
theorem part_cons (v : V) (k : Fin 3) (w : V) (j : Fin 3) (hw : G.he e w j ∈ part G e l v k) :
    part G e l w j = part G e l v k := by
  obtain ⟨u, ⟨hs, hp⟩ | ⟨m, hm, hp⟩⟩ := part_shape hl v k
  · rw [hp] at hw ⊢
    have hsu : ∀ i, part G e l u i = star G e u := fun i => by rw [part_O (src_all hl hs i), if_pos hs]
    simp only [star, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h <;> rw [part_he hl h, hsu]
  · rw [hp] at hw ⊢
    obtain ⟨hu1, hu2, hu3⟩ := atM hl hm
    have hw' : l (G.nb u m) (G.rp u m) = .M := by rw [hl.1 u m, hm]; rfl
    obtain ⟨hw1, hw2, hw3⟩ := atM hl hw'
    simp only [p4, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h
    · rw [part_he hl h, part_M hm]
    · rw [part_he hl h, part_O hu2, if_neg (not_src_of_M hl hm), hu3]
    · rw [part_he hl h, part_O hw2, if_neg (not_src_of_M hl hw'), hw3, p4_symm hl hm]

end Part

/-- A good labelling gives a partition of the edges into triples of total order `2N`. -/
theorem part_of_good (G : PG V) (e : V ≃ Fin N) (l : V → Fin 3 → Lab) (hl : G.Good l) :
    admitsPartition (G.edges e) (2 * N) := by
  classical
  set parts := Finset.univ.image (fun p : V × Fin 3 => part G e l p.1 p.2) with hpdef
  have props : ∀ P ∈ parts, P ⊆ G.edges e ∧ P.card = 3 ∧ (incidentVertices P).card = 4 := by
    intro P hP
    obtain ⟨⟨v, k⟩, -, rfl⟩ := Finset.mem_image.mp hP
    exact part_props hl v k
  have hdisj : ∀ P ∈ parts, ∀ Q ∈ parts, P ≠ Q → Disjoint P Q := by
    intro P hP Q hQ hne
    obtain ⟨⟨v, k⟩, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨⟨w, j⟩, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, i, rfl, -⟩ := (G.mem_edges e x).mp ((part_props hl v k).1 hx)
    exact hne ((part_cons hl v k y i hx).symm.trans (part_cons hl w j y i hx'))
  have hU : parts.biUnion id = G.edges e := by
    ext x
    simp only [hpdef, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id]
    constructor
    · rintro ⟨P, ⟨⟨v, k⟩, rfl⟩, hx⟩
      exact (part_props hl v k).1 hx
    · intro hx
      obtain ⟨y, i, rfl, -⟩ := (G.mem_edges e x).mp hx
      exact ⟨_, ⟨⟨y, i⟩, rfl⟩, part_mem hl y i⟩
  refine ⟨parts, fun P hP => (props P hP).2.1, hdisj, hU, ?_⟩
  have hsum : ∑ P ∈ parts, (incidentVertices P).card = 4 * parts.card := by
    rw [Finset.sum_congr rfl (fun P hP => (props P hP).2.2), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (G.edges e).card = 3 * parts.card := by
    rw [← hU, Finset.card_biUnion (s := parts) (t := id) (fun P hP Q hQ hne => hdisj P hP Q hQ hne)]
    simp only [id]
    rw [Finset.sum_congr rfl (fun P hP => (props P hP).2.1), Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 := G.two_card_edges e
  omega

/-! ## Partition of total order `2N` → good labelling -/

def deg (p : Finset (Edge N)) (a : Fin N) : ℕ := (p.filter (fun x => x.1 = a ∨ x.2 = a)).card

section Ext
variable (G : PG V) (e : V ≃ Fin N)

theorem edge_lt {x : Edge N} (hx : x ∈ G.edges e) : x.1 < x.2 := by
  simp only [edges, Finset.mem_filter] at hx
  exact hx.2.1

theorem mem_at {v : V} {x : Edge N} (hx : x ∈ G.edges e) (hv : x.1 = e v ∨ x.2 = e v) : ∃ k, x = G.he e v k := by
  have : x ∈ (G.edges e).filter (fun x => x.1 = e v ∨ x.2 = e v) := Finset.mem_filter.mpr ⟨hx, hv⟩
  rw [G.edges_at e v] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h <;> exact ⟨_, h⟩

theorem deg_eq {p : Finset (Edge N)} (hp : p ⊆ G.edges e) (v : V) :
    deg p (e v) = (Finset.univ.filter (fun k : Fin 3 => G.he e v k ∈ p)).card := by
  have : p.filter (fun x => x.1 = e v ∨ x.2 = e v) =
      (Finset.univ.filter (fun k => G.he e v k ∈ p)).image (G.he e v) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hi⟩
      obtain ⟨k, rfl⟩ := G.mem_at e (hp hx) hi
      exact ⟨k, hx, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, (G.he_ends e v k (e v)).mpr (Or.inl rfl)⟩
  rw [deg, this, Finset.card_image_of_injective _ (G.he_inj e v)]

/-- A part of the partition once every part has four vertices. -/
structure GP (p : Finset (Edge N)) : Prop where
  sub : p ⊆ G.edges e
  c3 : p.card = 3
  iv4 : (incidentVertices p).card = 4

theorem deg_le {p : Finset (Edge N)} (hp : G.GP e p) (a : Fin N) : deg p a ≤ 3 := by
  rw [← hp.c3]; exact Finset.card_filter_le _ _

theorem deg_pos {p : Finset (Edge N)} {v : V} {k : Fin 3} (hk : G.he e v k ∈ p) :
    1 ≤ deg p (e v) := by
  apply Finset.card_pos.mpr
  exact ⟨_, Finset.mem_filter.mpr ⟨hk, (G.he_ends e v k (e v)).mpr (Or.inl rfl)⟩⟩

theorem deg_pos' {p : Finset (Edge N)} {v : V} {k : Fin 3} (hk : G.he e v k ∈ p) :
    1 ≤ deg p (e (G.nb v k)) := by
  apply Finset.card_pos.mpr
  exact ⟨_, Finset.mem_filter.mpr ⟨hk, (G.he_ends e v k _).mpr (Or.inr rfl)⟩⟩

/-- Two edges with the same endpoints are equal. -/
theorem endpts_eq {y z : Edge N} (hy : y ∈ G.edges e) (hz : z ∈ G.edges e) (h1 : y.1 = z.1 ∨ y.1 = z.2)
    (h2 : y.2 = z.1 ∨ y.2 = z.2) : y = z := by
  have ly := G.edge_lt e hy
  have lz := G.edge_lt e hz
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2] at ly; exact absurd ly (lt_irrefl _)
  · exact Prod.ext h1 h2
  · rw [h1, h2] at ly; exact absurd (lt_trans ly lz) (lt_irrefl _)
  · rw [h1, h2] at ly; exact absurd ly (lt_irrefl _)

theorem iv3 (x y z : Edge N) :
    incidentVertices ({x, y, z} : Finset (Edge N)) = {x.1, x.2, y.1, y.2, z.1, z.2} := by
  ext a
  rw [mem_iv]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  constructor
  · rintro ((h | h) | (h | h) | (h | h)) <;> simp [h]
  · rintro (h | h | h | h | h | h) <;> simp [h]

theorem no_tri {u1 u2 u3 : V} (h12 : ∃ j, G.nb u1 j = u2) (h13 : ∃ j, G.nb u1 j = u3)
    (h23 : ∃ j, G.nb u2 j = u3) : False := by
  obtain ⟨j1, rfl⟩ := h12
  obtain ⟨j2, rfl⟩ := h13
  obtain ⟨j3, h⟩ := h23
  exact G.tf u1 j1 j3 j2 h

theorem adj_edge {y : Edge N} (hy : y ∈ G.edges e) : ∃ u j, e u = y.1 ∧ e (G.nb u j) = y.2 := by
  obtain ⟨v, k, rfl, hlt⟩ := (G.mem_edges e y).mp hy
  refine ⟨v, k, ?_, ?_⟩ <;> simp [he, hlt]

theorem adj_of_ends {y : Edge N} (hy : y ∈ G.edges e) {u w : V} (hu : e u = y.1 ∨ e u = y.2)
    (hw : e w = y.1 ∨ e w = y.2) (huw : u ≠ w) : ∃ j, G.nb u j = w := by
  obtain ⟨a, j, ha, hb⟩ := G.adj_edge e hy
  have hab : ∀ x : V, (e x = y.1 ∨ e x = y.2) → x = a ∨ x = G.nb a j := by
    intro x hx
    rcases hx with hx | hx
    · left; exact e.injective (hx.trans ha.symm)
    · right; exact e.injective (hx.trans hb.symm)
  rcases hab u hu with h1 | h1 <;> rcases hab w hw with h2 | h2
  · exact absurd (h1.trans h2.symm) huw
  · exact ⟨j, by rw [h1, h2]⟩
  · exact ⟨G.rp a j, by rw [h1, h2, G.nb_rp]⟩
  · exact absurd (h1.trans h2.symm) huw

/-- `y` has endpoint `a`. -/
def cont (y : Edge N) (a : Fin N) : Prop := y.1 = a ∨ y.2 = a

instance (y : Edge N) (a : Fin N) : Decidable (cont y a) := by unfold cont; infer_instance

theorem same_ends {y z : Edge N} (hy : y ∈ G.edges e) (hz : z ∈ G.edges e) {a b : Fin N} (hab : a ≠ b)
    (ya : cont y a) (yb : cont y b) (za : cont z a) (zb : cont z b) : y = z := by
  have ly := G.edge_lt e hy
  have lz := G.edge_lt e hz
  unfold cont at ya yb za zb
  rw [Fin.lt_def] at ly lz
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  simp only [Fin.ext_iff] at ya yb za zb
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem other_end {y : Edge N} (hy : y ∈ G.edges e) {c : Fin N} (hc : cont y c) : ∃ t, cont y t ∧ t ≠ c := by
  have ly := G.edge_lt e hy
  by_cases h : y.1 = c
  · exact ⟨y.2, Or.inr rfl, fun h' => by rw [h', ← h] at ly; exact lt_irrefl _ ly⟩
  · exact ⟨y.1, Or.inl rfl, h⟩

theorem new_end {x y : Edge N} (hx : x ∈ G.edges e) (hy : y ∈ G.edges e) (hxy : x ≠ y) :
    ∃ c, cont y c ∧ ¬ cont x c := by
  by_contra h
  push Not at h
  have h1 := h y.1 (Or.inl rfl)
  have h2 := h y.2 (Or.inr rfl)
  unfold cont at h1 h2
  exact hxy (G.endpts_eq e hy hx (by rcases h1 with h1 | h1 <;> simp [h1]) (by rcases h2 with h2 | h2 <;> simp [h2])).symm

theorem mem_iv3 {x y z : Edge N} {t : Fin N} (h : cont x t ∨ cont y t ∨ cont z t) :
    t ∈ incidentVertices ({x, y, z} : Finset (Edge N)) := by
  rw [mem_iv]
  rcases h with h | h | h
  · exact ⟨x, by simp, h⟩
  · exact ⟨y, by simp, h⟩
  · exact ⟨z, by simp, h⟩

theorem adj_cont {q : Edge N} (hq : q ∈ G.edges e) {c s : Fin N} (hqc : cont q c) (hqs : cont q s)
    (hsc : s ≠ c) : ∃ j, G.nb (e.symm c) j = e.symm s :=
  G.adj_of_ends e hq (by simp only [Equiv.apply_symm_apply]; exact hqc.imp Eq.symm Eq.symm)
    (by simp only [Equiv.apply_symm_apply]; exact hqs.imp Eq.symm Eq.symm) (fun h => hsc (e.symm.injective h).symm)

/-- Three distinct edges of a triangle-free graph touch at least four vertices. -/
theorem iv_ge4 {p : Finset (Edge N)} (hp : p ⊆ G.edges e) (hc : p.card = 3) : 4 ≤ (incidentVertices p).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hc
  have hx : x ∈ G.edges e := hp (by simp)
  have hy : y ∈ G.edges e := hp (by simp)
  have hz : z ∈ G.edges e := hp (by simp)
  have lx := G.edge_lt e hx
  obtain ⟨c, hcy, hcx⟩ := G.new_end e hx hy hxy
  have c1 : c ≠ x.1 := fun h => hcx (Or.inl h.symm)
  have c2 : c ≠ x.2 := fun h => hcx (Or.inr h.symm)
  have hS : ({x.1, x.2, c} : Finset (Fin N)) = incidentVertices {x, y, z} := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact mem_iv3 (Or.inl (Or.inl rfl))
      · exact mem_iv3 (Or.inl (Or.inr rfl))
      · exact mem_iv3 (Or.inr (Or.inl hcy))
    · rw [card3 (ne_of_lt lx) (Ne.symm c1) (Ne.symm c2)]
      omega
  have inS : ∀ t, (cont y t ∨ cont z t) → t = x.1 ∨ t = x.2 ∨ t = c := by
    intro t ht
    have := mem_iv3 (x := x) (Or.inr ht)
    rw [← hS] at this
    simpa using this
  obtain ⟨c', hcz, hcx'⟩ := G.new_end e hx hz hxz
  have hc' : c' = c := by
    rcases inS c' (Or.inr hcz) with h | h | h
    · exact absurd (Or.inl h.symm) hcx'
    · exact absurd (Or.inr h.symm) hcx'
    · exact h
  rw [hc'] at hcz
  obtain ⟨t, hty, htc⟩ := G.other_end e hy hcy
  obtain ⟨t', htz, htc'⟩ := G.other_end e hz hcz
  have ht : t = x.1 ∨ t = x.2 := by
    rcases inS t (Or.inl hty) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h htc
  have ht' : t' = x.1 ∨ t' = x.2 := by
    rcases inS t' (Or.inr htz) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h htc'
  by_cases htt : t = t'
  · rw [← htt] at htz
    exact hyz (G.same_ends e hy hz (Ne.symm htc) hcy hty hcz htz)
  · -- a triangle on x.1, x.2, c
    have a12 : e.symm x.1 ≠ e.symm x.2 := fun h => (ne_of_lt lx) (e.symm.injective h)
    have a31 : e.symm c ≠ e.symm x.1 := fun h => c1 (e.symm.injective h)
    have a32 : e.symm c ≠ e.symm x.2 := fun h => c2 (e.symm.injective h)
    have adj12 := G.adj_cont e hx (c := x.1) (s := x.2) (Or.inl rfl) (Or.inr rfl) (ne_of_lt lx).symm
    have e1 := G.adj_cont e hy hcy hty htc
    have e2 := G.adj_cont e hz hcz htz htc'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact htt rfl
    · exact G.no_tri e1 e2 adj12
    · exact G.no_tri e2 e1 adj12
    · exact htt rfl

theorem cont_he (v : V) (k : Fin 3) (t : Fin N) : cont (G.he e v k) t ↔ (e v = t ∨ e (G.nb v k) = t) :=
  G.he_ends e v k t

theorem only_ports {p : Finset (Edge N)} (hp : G.GP e p) {v : V} {k : Fin 3} (hk : G.he e v k ∈ p)
    (h1 : deg p (e v) = 1) : ∀ i, G.he e v i ∈ p → i = k := by
  rw [G.deg_eq e hp.sub] at h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  have hk' : k ∈ Finset.univ.filter (fun i => G.he e v i ∈ p) := by simp [hk]
  rw [ha, Finset.mem_singleton] at hk'
  intro i hi
  have : i ∈ Finset.univ.filter (fun i => G.he e v i ∈ p) := by simp [hi]
  rw [ha, Finset.mem_singleton] at this
  rw [this, hk']

theorem f3 {p : Finset (Edge N)} (hp : G.GP e p) {v : V} (h : deg p (e v) = 3) (k : Fin 3) :
    deg p (e (G.nb v k)) = 1 := by
  rw [G.deg_eq e hp.sub] at h
  have hall : ∀ i, G.he e v i ∈ p := by
    have := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
    intro i
    have hi : i ∈ Finset.univ.filter (fun i => G.he e v i ∈ p) := by rw [this]; simp
    simpa using hi
  have hpe : p = {G.he e v 0, G.he e v 1, G.he e v 2} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hall _
    · rw [hp.c3]
      exact le_of_eq (card3 (fun h => absurd (G.he_inj e v h) (by decide))
        (fun h => absurd (G.he_inj e v h) (by decide)) (fun h => absurd (G.he_inj e v h) (by decide))).symm
  rw [G.deg_eq e hp.sub]
  have : Finset.univ.filter (fun j => G.he e (G.nb v k) j ∈ p) = {G.rp v k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      rw [hpe] at hj
      have : ∃ i, G.he e (G.nb v k) j = G.he e v i := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h <;> exact ⟨_, h⟩
      obtain ⟨i, hi⟩ := this
      rcases (G.he_eq_iff e v (G.nb v k) i j).mp hi.symm with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1 (G.irr v k)
      · rw [h2, G.inj v h1]
    · rintro rfl
      rw [G.he_flip]
      exact hall k
  rw [this, Finset.card_singleton]

theorem fi {p : Finset (Edge N)} (hp : G.GP e p) {v : V} {k : Fin 3} (hk : G.he e v k ∈ p)
    (h1 : deg p (e v) = 1) (h2 : deg p (e (G.nb v k)) = 1) : False := by
  have ov := G.only_ports e hp hk h1
  have hk' : G.he e (G.nb v k) (G.rp v k) ∈ p := by rw [G.he_flip]; exact hk
  have ow := G.only_ports e hp hk' h2
  have hq : (p.erase (G.he e v k)).card = 2 := by rw [Finset.card_erase_of_mem hk, hp.c3]
  obtain ⟨y, z, hyz, hq'⟩ := Finset.card_eq_two.mp hq
  have hyp : y ∈ p.erase (G.he e v k) := by rw [hq']; simp
  have hzp : z ∈ p.erase (G.he e v k) := by rw [hq']; simp
  have noc : ∀ t ∈ p.erase (G.he e v k), ¬ cont t (e v) ∧ ¬ cont t (e (G.nb v k)) := by
    intro t ht
    obtain ⟨htne, htp⟩ := Finset.mem_erase.mp ht
    constructor
    · intro hc
      obtain ⟨i, rfl⟩ := G.mem_at e (hp.sub htp) hc
      exact htne (by rw [ov i htp])
    · intro hc
      obtain ⟨j, rfl⟩ := G.mem_at e (hp.sub htp) hc
      exact htne (by rw [ow j htp, G.he_flip])
  have hy := hp.sub (Finset.mem_of_mem_erase hyp)
  have hz := hp.sub (Finset.mem_of_mem_erase hzp)
  have ly := G.edge_lt e hy
  obtain ⟨y1, y2⟩ := noc y hyp
  obtain ⟨z1, z2⟩ := noc z hzp
  have hvw : e v ≠ e (G.nb v k) := fun h => G.irr v k (e.injective h).symm
  have mem : ∀ t, (cont (G.he e v k) t ∨ cont y t ∨ cont z t) → t ∈ incidentVertices p := by
    intro t ht
    rw [mem_iv]
    rcases ht with ht | ht | ht
    · exact ⟨_, hk, ht⟩
    · exact ⟨y, Finset.mem_of_mem_erase hyp, ht⟩
    · exact ⟨z, Finset.mem_of_mem_erase hzp, ht⟩
  have hS : ({e v, e (G.nb v k), y.1, y.2} : Finset (Fin N)) = incidentVertices p := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact mem _ (Or.inl ((G.cont_he e v k _).mpr (Or.inl rfl)))
      · exact mem _ (Or.inl ((G.cont_he e v k _).mpr (Or.inr rfl)))
      · exact mem _ (Or.inr (Or.inl (Or.inl rfl)))
      · exact mem _ (Or.inr (Or.inl (Or.inr rfl)))
    · rw [hp.iv4, card4 hvw (fun h => y1 (Or.inl h.symm)) (fun h => y1 (Or.inr h.symm))
        (fun h => y2 (Or.inl h.symm)) (fun h => y2 (Or.inr h.symm)) (ne_of_lt ly)]
  have inS : ∀ t, cont z t → t = y.1 ∨ t = y.2 := by
    intro t ht
    have := mem t (Or.inr (Or.inr ht))
    rw [← hS] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h | h
    · exact absurd (h ▸ ht) z1
    · exact absurd (h ▸ ht) z2
    · exact Or.inl h
    · exact Or.inr h
  apply hyz
  symm
  apply G.endpts_eq e hz hy
  · rcases inS z.1 (Or.inl rfl) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rcases inS z.2 (Or.inr rfl) with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem deg3 {x y z : Edge N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (t : Fin N) :
    deg {x, y, z} t = (if cont x t then 1 else 0) + (if cont y t then 1 else 0) + (if cont z t then 1 else 0) := by
  unfold deg
  rw [Finset.card_filter, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
  simp only [cont]
  ring

theorem f2 {p : Finset (Edge N)} (hp : G.GP e p) {v : V} (h : deg p (e v) = 2) {i j : Fin 3} (hij : i ≠ j)
    (hi : G.he e v i ∈ p) (hj : G.he e v j ∈ p) :
    (deg p (e (G.nb v i)) = 1 ∧ deg p (e (G.nb v j)) = 2) ∨
    (deg p (e (G.nb v i)) = 2 ∧ deg p (e (G.nb v j)) = 1) := by
  -- only the ports `i, j` of `v` are in `p`
  have only : ∀ t, G.he e v t ∈ p → t = i ∨ t = j := by
    intro t ht
    by_contra hc
    push Not at hc
    rw [G.deg_eq e hp.sub] at h
    have hsub : ({i, j, t} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun k => G.he e v k ∈ p) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl <;> simp [hi, hj, ht]
    have := Finset.card_le_card hsub
    rw [card3 hij (Ne.symm hc.1) (Ne.symm hc.2), h] at this
    omega
  set x := G.he e v i with hxdef
  set y := G.he e v j with hydef
  have hxy : x ≠ y := fun h' => hij (G.he_inj e v h')
  have hq : ((p.erase x).erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hj⟩), Finset.card_erase_of_mem hi, hp.c3]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hq
  have hgm : g ∈ (p.erase x).erase y := by rw [hg]; simp
  obtain ⟨hgy, hgm'⟩ := Finset.mem_erase.mp hgm
  obtain ⟨hgx, hgp⟩ := Finset.mem_erase.mp hgm'
  have hpe : p = {x, y, g} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hgp
    · rw [hp.c3, card3 hxy (Ne.symm hgx) (Ne.symm hgy)]
  have hg_e : g ∈ G.edges e := hp.sub hgp
  have gv : ¬ cont g (e v) := by
    intro hc
    obtain ⟨t, ht⟩ := G.mem_at e hg_e hc
    rcases only t (ht ▸ hgp) with rfl | rfl
    · exact hgx ht
    · exact hgy ht
  set a := e (G.nb v i) with hadef
  set b := e (G.nb v j) with hbdef
  have hab : a ≠ b := fun h' => hij (G.inj v (e.injective h'))
  have hva : e v ≠ a := fun h' => G.irr v i (e.injective h').symm
  have hvb : e v ≠ b := fun h' => G.irr v j (e.injective h').symm
  have xa : cont x a := (G.cont_he e v i a).mpr (Or.inr rfl)
  have yb : cont y b := (G.cont_he e v j b).mpr (Or.inr rfl)
  have ya : ¬ cont y a := fun hc => by
    rcases (G.cont_he e v j a).mp hc with h' | h'
    · exact hva h'
    · exact hab h'.symm
  have xb : ¬ cont x b := fun hc => by
    rcases (G.cont_he e v i b).mp hc with h' | h'
    · exact hvb h'
    · exact hab h'
  have da : deg p a = 1 + (if cont g a then 1 else 0) := by
    rw [hpe, deg3 hxy (Ne.symm hgx) (Ne.symm hgy), if_pos xa, if_neg ya]
  have db : deg p b = 1 + (if cont g b then 1 else 0) := by
    rw [hpe, deg3 hxy (Ne.symm hgx) (Ne.symm hgy), if_neg xb, if_pos yb]
  have lg := G.edge_lt e hg_e
  by_cases ga : cont g a <;> by_cases gb : cont g b
  · -- `g = ab`: only three vertices
    exfalso
    have hsub : incidentVertices p ⊆ {e v, a, b} := by
      intro t ht
      rw [mem_iv] at ht
      obtain ⟨w, hw, hwt⟩ := ht
      rw [hpe] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · rcases (G.cont_he e v i t).mp hwt with h' | h' <;> simp [← h', hadef]
      · rcases (G.cont_he e v j t).mp hwt with h' | h' <;> simp [← h', hbdef]
      · simp only [cont] at ga gb
        rcases hwt with h' | h' <;> rcases ga with h1 | h1 <;> rcases gb with h2 | h2
        · exact absurd (h1.symm.trans h2) hab
        · exact Or.inr (Or.inl (h'.symm.trans h1))
        · exact Or.inr (Or.inr (h'.symm.trans h2))
        · exact absurd (h1.symm.trans h2) hab
        · exact absurd (h1.symm.trans h2) hab
        · exact Or.inr (Or.inr (h'.symm.trans h2))
        · exact Or.inr (Or.inl (h'.symm.trans h1))
        · exact absurd (h1.symm.trans h2) hab
    have := Finset.card_le_card hsub
    rw [hp.iv4] at this
    have := (Finset.card_le_three : ({e v, a, b} : Finset (Fin N)).card ≤ 3)
    omega
  · right; rw [da, db, if_pos ga, if_neg gb]; norm_num
  · left; rw [da, db, if_neg ga, if_pos gb]; norm_num
  · -- five vertices
    exfalso
    have h1 : g.1 ≠ g.2 := ne_of_lt lg
    have hsub : ({e v, a, b, g.1, g.2} : Finset (Fin N)) ⊆ incidentVertices p := by
      intro t ht
      rw [mem_iv]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact ⟨x, hi, (G.cont_he e v i _).mpr (Or.inl rfl)⟩
      · exact ⟨x, hi, xa⟩
      · exact ⟨y, hj, yb⟩
      · exact ⟨g, hgp, Or.inl rfl⟩
      · exact ⟨g, hgp, Or.inr rfl⟩
    have := Finset.card_le_card hsub
    rw [hp.iv4] at this
    have g1v : g.1 ≠ e v := fun h' => gv (Or.inl h')
    have g2v : g.2 ≠ e v := fun h' => gv (Or.inr h')
    have g1a : g.1 ≠ a := fun h' => ga (Or.inl h')
    have g2a : g.2 ≠ a := fun h' => ga (Or.inr h')
    have g1b : g.1 ≠ b := fun h' => gb (Or.inl h')
    have g2b : g.2 ≠ b := fun h' => gb (Or.inr h')
    rw [Finset.card_insert_of_notMem (by simp [hva, hvb, Ne.symm g1v, Ne.symm g2v]),
      card4 hab (Ne.symm g1a) (Ne.symm g2a) (Ne.symm g1b) (Ne.symm g2b) h1] at this
    omega

/-- The two endpoint degrees of an edge of a good part differ, unless both are 2. -/
theorem fne {p : Finset (Edge N)} (hp : G.GP e p) {v : V} {k : Fin 3} (hk : G.he e v k ∈ p) :
    deg p (e v) ≠ deg p (e (G.nb v k)) ∨ (deg p (e v) = 2 ∧ deg p (e (G.nb v k)) = 2) := by
  have a1 := G.deg_pos e hk
  have b1 := G.deg_pos' e hk
  have a3 := G.deg_le e hp (e v)
  have b3 := G.deg_le e hp (e (G.nb v k))
  by_cases ha : deg p (e v) = 3
  · left; rw [ha, G.f3 e hp ha k]; omega
  by_cases hb : deg p (e (G.nb v k)) = 3
  · left
    have hk' : G.he e (G.nb v k) (G.rp v k) ∈ p := by rw [G.he_flip]; exact hk
    have := G.f3 e hp hb (G.rp v k)
    rw [G.nb_rp] at this
    rw [this, hb]; omega
  by_cases h1 : deg p (e v) = 1 ∧ deg p (e (G.nb v k)) = 1
  · exact absurd (G.fi e hp hk h1.1 h1.2) id
  omega

end Ext

def labd (a b : ℕ) : Lab := if a = 2 ∧ b = 2 then .M else if b < a then .O else .I

theorem labd_swap {a b : ℕ} (h : a ≠ b ∨ (a = 2 ∧ b = 2)) : labd b a = (labd a b).flip := by
  unfold labd
  split_ifs <;> first | rfl | omega

theorem ok3 : okv (labd 3 1) (labd 3 1) (labd 3 1) := by decide

theorem ok111 {b0 b1 b2 : ℕ} (h0 : 2 ≤ b0) (h0' : b0 ≤ 3) (h1 : 2 ≤ b1) (h1' : b1 ≤ 3) (h2 : 2 ≤ b2)
    (h2' : b2 ≤ 3) : okv (labd 1 b0) (labd 1 b1) (labd 1 b2) := by
  interval_cases b0 <;> interval_cases b1 <;> interval_cases b2 <;> decide

theorem ok221 {b0 b1 b2 : ℕ} (h01 : (b0 = 1 ∧ b1 = 2) ∨ (b0 = 2 ∧ b1 = 1)) (h2 : 2 ≤ b2) (h2' : b2 ≤ 3) :
    okv (labd 2 b0) (labd 2 b1) (labd 1 b2) := by
  rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases b2 <;> decide

theorem ok122 {b0 b1 b2 : ℕ} (h12 : (b1 = 1 ∧ b2 = 2) ∨ (b1 = 2 ∧ b2 = 1)) (h0 : 2 ≤ b0) (h0' : b0 ≤ 3) :
    okv (labd 1 b0) (labd 2 b1) (labd 2 b2) := by
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases b0 <;> decide

theorem ok212 {b0 b1 b2 : ℕ} (h02 : (b0 = 1 ∧ b2 = 2) ∨ (b0 = 2 ∧ b2 = 1)) (h1 : 2 ≤ b1) (h1' : b1 ≤ 3) :
    okv (labd 2 b0) (labd 1 b1) (labd 2 b2) := by
  rcases h02 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases b1 <;> decide

theorem cnt3 {α : Type} [DecidableEq α] (P : Fin 3 → α) (k : Fin 3) :
    (Finset.univ.filter (fun i => P i = P k)).card =
      (if P 0 = P k then 1 else 0) + (if P 1 = P k then 1 else 0) + (if P 2 = P k then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_three]

/-- A partition of the edges into triples of total order `2N` gives a good labelling. -/
theorem good_of_part (G : PG V) (e : V ≃ Fin N) (h : admitsPartition (G.edges e) (2 * N)) :
    ∃ l, G.Good l := by
  classical
  obtain ⟨parts, hc3, hdisj, hU, hsum⟩ := h
  have hsub : ∀ p ∈ parts, p ⊆ G.edges e := fun p hp x hx => by
    rw [← hU]; exact Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
  have hcard : (G.edges e).card = 3 * parts.card := by
    rw [← hU, Finset.card_biUnion (s := parts) (t := id) (fun P hP Q hQ hne => hdisj P hP Q hQ hne)]
    simp only [id]
    rw [Finset.sum_congr rfl (fun P hP => hc3 P hP), Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 := G.two_card_edges e
  have hge : ∀ p ∈ parts, 4 ≤ (incidentVertices p).card := fun p hp => G.iv_ge4 e (hsub p hp) (hc3 p hp)
  have h4 : ∀ p ∈ parts, (incidentVertices p).card = 4 := by
    have hle : ∑ p ∈ parts, (4 : ℕ) ≤ ∑ p ∈ parts, (incidentVertices p).card := Finset.sum_le_sum hge
    have heq : ∑ p ∈ parts, (4 : ℕ) = ∑ p ∈ parts, (incidentVertices p).card := by
      apply le_antisymm hle
      rw [Finset.sum_const, smul_eq_mul]
      omega
    intro p hp
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp heq p hp).symm
  have hgp : ∀ p ∈ parts, G.GP e p := fun p hp => ⟨hsub p hp, hc3 p hp, h4 p hp⟩
  have hex : ∀ x ∈ G.edges e, ∃ p ∈ parts, x ∈ p := fun x hx => by
    rw [← hU] at hx
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨p, hp, hx⟩
  let pof : Edge N → Finset (Edge N) := fun x => if hx : ∃ p ∈ parts, x ∈ p then hx.choose else ∅
  have pof_spec : ∀ x ∈ G.edges e, pof x ∈ parts ∧ x ∈ pof x := by
    intro x hx
    have hx' := hex x hx
    simp only [pof, hx', dif_pos]
    exact hx'.choose_spec
  have pof_uniq : ∀ x ∈ G.edges e, ∀ p ∈ parts, x ∈ p → pof x = p := by
    intro x hx p hp hxp
    obtain ⟨h1, h2⟩ := pof_spec x hx
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ h1 _ hp hne) h2 hxp
  let l : V → Fin 3 → Lab := fun v k =>
    labd (deg (pof (G.he e v k)) (e v)) (deg (pof (G.he e v k)) (e (G.nb v k)))
  refine ⟨l, ?_, ?_⟩
  · intro v k
    simp only [l, G.he_flip, G.nb_rp]
    obtain ⟨hP, hx⟩ := pof_spec _ (G.he_mem e v k)
    exact labd_swap (G.fne e (hgp _ hP) hx)
  · intro v
    set P : Fin 3 → Finset (Edge N) := fun k => pof (G.he e v k) with hPdef
    have hPp : ∀ k, P k ∈ parts := fun k => (pof_spec _ (G.he_mem e v k)).1
    have hPm : ∀ k, G.he e v k ∈ P k := fun k => (pof_spec _ (G.he_mem e v k)).2
    have hmemP : ∀ i k, G.he e v i ∈ P k ↔ P i = P k := by
      intro i k
      constructor
      · intro h; exact pof_uniq _ (G.he_mem e v i) _ (hPp k) h
      · intro h; rw [← h]; exact hPm i
    have hd : ∀ k, deg (P k) (e v) =
        (if P 0 = P k then 1 else 0) + (if P 1 = P k then 1 else 0) + (if P 2 = P k then 1 else 0) := by
      intro k
      rw [G.deg_eq e (hsub _ (hPp k)) v, ← cnt3 P k]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmemP]
    have hb3 : ∀ k, deg (P k) (e (G.nb v k)) ≤ 3 := fun k => G.deg_le e (hgp _ (hPp k)) _
    have hb1 : ∀ k, 1 ≤ deg (P k) (e (G.nb v k)) := fun k => G.deg_pos' e (hPm k)
    have hfi : ∀ k, deg (P k) (e v) = 1 → 2 ≤ deg (P k) (e (G.nb v k)) := by
      intro k hk
      have := hb1 k
      by_contra hc
      exact G.fi e (hgp _ (hPp k)) (hPm k) hk (by omega)
    show okv (labd (deg (P 0) (e v)) (deg (P 0) (e (G.nb v 0)))) (labd (deg (P 1) (e v)) (deg (P 1) (e (G.nb v 1))))
      (labd (deg (P 2) (e v)) (deg (P 2) (e (G.nb v 2))))
    by_cases h01 : P 0 = P 1 <;> by_cases h12 : P 1 = P 2 <;> by_cases h02 : P 0 = P 2
    · have d0 : deg (P 0) (e v) = 3 := by rw [hd]; simp [h01, h12]
      have d1 : deg (P 1) (e v) = 3 := by rw [hd]; simp [h01, h12]
      have d2 : deg (P 2) (e v) = 3 := by rw [hd]; simp [h01, h12]
      rw [d0, d1, d2, G.f3 e (hgp _ (hPp 0)) d0, G.f3 e (hgp _ (hPp 1)) d1, G.f3 e (hgp _ (hPp 2)) d2]
      exact ok3
    · exact absurd (h01.trans h12) h02
    · exact absurd (h01.symm.trans h02) h12
    · have d0 : deg (P 0) (e v) = 2 := by rw [hd]; simp [h01, h12, Ne.symm h12]
      have d1 : deg (P 1) (e v) = 2 := by rw [hd]; simp [h01, h12, Ne.symm h12]
      have d2 : deg (P 2) (e v) = 1 := by rw [hd]; simp [h01, h12, Ne.symm h12]
      have hf := G.f2 e (hgp _ (hPp 0)) d0 (i := 0) (j := 1) (by decide) (hPm 0) ((hmemP 1 0).mpr h01.symm)
      have b2 := hfi 2 d2
      rw [d0, d1, d2, ← h01]
      exact ok221 hf b2 (hb3 2)
    · exact absurd (h02.trans h12.symm) h01
    · have d0 : deg (P 0) (e v) = 1 := by rw [hd]; simp [h12, h01, Ne.symm h01, h02, Ne.symm h02]
      have d1 : deg (P 1) (e v) = 2 := by rw [hd]; simp [h12, h01, Ne.symm h01, h02, Ne.symm h02]
      have d2 : deg (P 2) (e v) = 2 := by rw [hd]; simp [h12, h01, Ne.symm h01, h02, Ne.symm h02]
      have hf := G.f2 e (hgp _ (hPp 1)) d1 (i := 1) (j := 2) (by decide) (hPm 1) ((hmemP 2 1).mpr h12.symm)
      have b0 := hfi 0 d0
      rw [d0, d1, d2, ← h12]
      exact ok122 hf b0 (hb3 0)
    · have d0 : deg (P 0) (e v) = 2 := by rw [hd]; simp [h02, h01, Ne.symm h01, h12, Ne.symm h12]
      have d1 : deg (P 1) (e v) = 1 := by rw [hd]; simp [h02, h01, Ne.symm h01, h12, Ne.symm h12]
      have d2 : deg (P 2) (e v) = 2 := by rw [hd]; simp [h02, h01, Ne.symm h01, h12, Ne.symm h12]
      have hf := G.f2 e (hgp _ (hPp 0)) d0 (i := 0) (j := 2) (by decide) (hPm 0) ((hmemP 2 0).mpr h02.symm)
      have b1 := hfi 1 d1
      rw [d0, d1, d2, ← h02]
      exact ok212 hf b1 (hb3 1)
    · have d0 : deg (P 0) (e v) = 1 := by
        rw [hd]; simp [h01, Ne.symm h01, h12, Ne.symm h12, h02, Ne.symm h02]
      have d1 : deg (P 1) (e v) = 1 := by
        rw [hd]; simp [h01, Ne.symm h01, h12, Ne.symm h12, h02, Ne.symm h02]
      have d2 : deg (P 2) (e v) = 1 := by
        rw [hd]; simp [h01, Ne.symm h01, h12, Ne.symm h12, h02, Ne.symm h02]
      have b0 := hfi 0 d0
      have b1 := hfi 1 d1
      have b2 := hfi 2 d2
      rw [d0, d1, d2]
      exact ok111 b0 (hb3 0) b1 (hb3 1) b2 (hb3 2)

end PG
end G43
