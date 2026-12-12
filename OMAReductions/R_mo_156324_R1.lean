import OMAStatements.S_mo_156324

/-!
Replace each vertex of a loopless 2-in, 2-out digraph by a square. Put the
two outgoing ports on one diagonal and the two incoming ports on the other.
The original arcs become a perfect matching between outgoing and incoming ports.

A partition into two induced cycles gives each vertex exactly one neighbor in
the other cycle. A monochromatic square would constitute a whole cycle of
length four, whereas every cycle in the partition has length at least six.
A square with one port of either color, or with a monochromatic diagonal,
would give some vertex two neighbors of the other color. Thus each cycle uses
one internal edge at every square. The two cycles contract to directed spanning
cycles with disjoint arc sets. Conversely, a decomposition into two directed
Hamiltonian cycles expands to two induced cycles of equal length.

The source hardness is Bang-Jensen and Yeo, Arc-disjoint spanning sub(di)graphs
in digraphs, Theoretical Computer Science 438 (2012), Theorem 2.1.
https://imada.sdu.dk/u/jbj/DM209/TCSfinalnov11.pdf#page=5
-/

namespace OMA.R_mo_156324_R1

private abbrev Ports (n : ℕ) := Fin n × Bool
private abbrev Vertices (n : ℕ) := Bool × Ports n
private abbrev Wire (n : ℕ) := Equiv.Perm (Ports n)

/-- The first coordinate of a port names its vertex of the digraph. -/
private def Loopless {n : ℕ} (w : Wire n) : Prop :=
  ∀ p, (w p).1 ≠ p.1

/-- The false layer consists of outgoing ports and the true layer of incoming ports.
The four ports at each original vertex form a square, and the wire is an external matching. -/
private def expansion {n : ℕ} (w : Wire n) : SimpleGraph (Vertices n) where
  Adj x y := if x.1 = y.1 then False
    else x.2.1 = y.2.1 ∨ (if x.1 then w y.2 = x.2 else w x.2 = y.2)
  symm := by
    constructor
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    cases a <;> cases b <;> simp_all
    all_goals tauto
  loopless := by constructor; rintro ⟨a, x⟩; simp

private def external {n : ℕ} (w : Wire n) (x : Vertices n) : Vertices n :=
  if x.1 then (false, w.symm x.2) else (true, w x.2)

private def internal {n : ℕ} (x : Vertices n) (b : Bool) : Vertices n :=
  (!x.1, x.2.1, b)

private lemma external_involutive {n : ℕ} (w : Wire n) : Function.Involutive (external w) := by
  rintro ⟨a, p⟩
  cases a <;> simp [external]

private lemma adj_iff {n : ℕ} (w : Wire n) (x y : Vertices n) :
    (expansion w).Adj x y ↔ y = internal x false ∨ y = internal x true ∨ y = external w x := by
  rcases x with ⟨a, i, p⟩
  rcases y with ⟨b, j, q⟩
  cases a <;> cases b <;> cases q <;>
    simp [expansion, internal, external, Equiv.eq_symm_apply]
  all_goals grind

private lemma external_vertex_ne {n : ℕ} {w : Wire n} (hw : Loopless w) (x : Vertices n) :
    (external w x).2.1 ≠ x.2.1 := by
  rcases x with ⟨a, p⟩
  cases a
  · exact hw p
  · simpa [external, ne_comm] using hw (w.symm p)

private lemma neighborSet_eq {n : ℕ} (w : Wire n) (x : Vertices n) :
    (expansion w).neighborSet x = {internal x false, internal x true, external w x} := by
  ext y
  simp [adj_iff]

private lemma cubic {n : ℕ} {w : Wire n} (hw : Loopless w) (x : Vertices n) :
    ((expansion w).neighborSet x).ncard = 3 := by
  have h₀ : internal x false ≠ external w x := by
    intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact external_vertex_ne hw x h'
  have h₁ : internal x true ≠ external w x := by
    intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact external_vertex_ne hw x h'
  have h₂ : internal x false ≠ internal x true := by simp [internal]
  rw [neighborSet_eq w]
  rw [Set.ncard_insert_of_notMem (by simpa using And.intro h₂ h₀),
    Set.ncard_pair h₁]

/-- The truth values of the comparisons with the three neighbors sum to one. -/
private def OneOpposite (a b c d : Bool) : Prop :=
  (a != b).toNat + (a != c).toNat + (a != d).toNat = 1

private lemma square_colors :
    ∀ a b c d ea eb ec ed : Bool,
      OneOpposite a c d ea → OneOpposite b c d eb →
      OneOpposite c a b ec → OneOpposite d a b ed →
      ¬ (a = b ∧ a = c ∧ a = d) →
      a ≠ b ∧ c ≠ d ∧ ea = a ∧ eb = b ∧ ec = c ∧ ed = d := by
  unfold OneOpposite
  decide


private def monochromatic {V : Type*} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private structure GoodColoring {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop where
  outside : ∀ x, ∃! y, G.Adj x y ∧ c x ≠ c y
  reachable : ∀ x y, c x = c y → (monochromatic G c).Reachable x y

private lemma oneOpposite_of_unique {V : Type*} (c : V → Bool) (x a b d : V)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hu : ∃! y, (y = a ∨ y = b ∨ y = d) ∧ c x ≠ c y) :
    OneOpposite (c x) (c a) (c b) (c d) := by
  obtain ⟨y, ⟨hy, hdiff⟩, huniq⟩ := hu
  have uniq : ∀ z, (z = a ∨ z = b ∨ z = d) → z ≠ y → c x = c z := by
    intro z hz hzy
    by_contra h
    exact hzy (huniq z ⟨hz, h⟩)
  rcases hy with rfl | rfl | rfl
  · have hb := uniq b (Or.inr (Or.inl rfl)) hab.symm
    have hd := uniq d (Or.inr (Or.inr rfl)) had.symm
    rw [← hb, ← hd]
    cases hx : c x <;> cases hy : c y <;> simp_all [OneOpposite]
  · have ha := uniq a (Or.inl rfl) hab
    have hd := uniq d (Or.inr (Or.inr rfl)) hbd.symm
    rw [← ha, ← hd]
    cases hx : c x <;> cases hy : c y <;> simp_all [OneOpposite]
  · have ha := uniq a (Or.inl rfl) had
    have hb := uniq b (Or.inr (Or.inl rfl)) hbd
    rw [← ha, ← hb]
    cases hx : c x <;> cases hy : c y <;> simp_all [OneOpposite]

private lemma local_colors {n : ℕ} {w : Wire n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : GoodColoring (expansion w) c) (x : Vertices n) :
    OneOpposite (c x) (c (internal x false)) (c (internal x true)) (c (external w x)) := by
  apply oneOpposite_of_unique
  · simp [internal]
  · intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact external_vertex_ne hw x h'
  · intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact external_vertex_ne hw x h'
  · simpa only [adj_iff] using hc.outside x

private lemma square_not_mono {n : ℕ} {w : Wire n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : GoodColoring (expansion w) c) (i : Fin n)
    (hl : ∃ y : Vertices n, y.2.1 ≠ i ∧ c y = c (false, i, false)) :
    ¬ (c (false, i, false) = c (false, i, true) ∧
       c (false, i, false) = c (true, i, false) ∧
       c (false, i, false) = c (true, i, true)) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hs : ∀ x : Vertices n, x.2.1 = i → c x = c (false, i, false) := by
    rintro ⟨b, j, d⟩ hj
    change j = i at hj
    subst j
    cases b <;> cases d <;> first | rfl | exact h₁.symm | exact h₂.symm | exact h₃.symm
  have closed : ∀ x y, x.2.1 = i → (monochromatic (expansion w) c).Adj x y →
      y.2.1 = i := by
    intro x y hx hxy
    change (expansion w).Adj x y ∧ c x = c y at hxy
    rcases (adj_iff w x y).mp hxy.1 with rfl | rfl | rfl
    · exact hx
    · exact hx
    · have h0 := hs (internal x false) hx
      have h1 := hs (internal x true) hx
      have h := local_colors hw hc x
      have hExt : c (external w x) = c (false, i, false) := hxy.2.symm.trans (hs x hx)
      simp [OneOpposite, h0, h1, hs x hx, hExt] at h
  have hclosed : ∀ y, (monochromatic (expansion w) c).Reachable (false, i, false) y →
      y.2.1 = i := by
    intro y h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hxy ih => exact closed _ _ ih hxy
  obtain ⟨y, hy, hcol⟩ := hl
  exact hy (hclosed y (hc.reachable _ _ hcol.symm))

private lemma split_square {n : ℕ} {w : Wire n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : GoodColoring (expansion w) c) (i : Fin n)
    (hl : ∃ y : Vertices n, y.2.1 ≠ i ∧ c y = c (false, i, false)) :
    c (false, i, false) ≠ c (false, i, true) ∧
    c (true, i, false) ≠ c (true, i, true) ∧
    ∀ a b : Bool, c (external w (a, i, b)) = c (a, i, b) := by
  have h₀ := local_colors hw hc (false, i, false)
  have h₁ := local_colors hw hc (false, i, true)
  have h₂ := local_colors hw hc (true, i, false)
  have h₃ := local_colors hw hc (true, i, true)
  obtain ⟨ha, hb, h₀', h₁', h₂', h₃'⟩ :=
    square_colors _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃ (square_not_mono hw hc i hl)
  exact ⟨ha, hb, by intro a b; cases a <;> cases b <;> assumption⟩


private def coloredArc {n : ℕ} (w : Wire n) (paint : Ports n → Bool) (b : Bool)
    (i j : Fin n) : Prop :=
  ∃ p : Ports n, p.1 = i ∧ (w p).1 = j ∧ paint p = b

private def contracted {n : ℕ} (w : Wire n) (paint : Ports n → Bool) (b : Bool) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (coloredArc w paint b i j ∨ coloredArc w paint b j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each color has one incoming and one outgoing arc per vertex. Weak
connectivity of such a spanning directed graph says it is a Hamiltonian cycle. -/
private def Decomposes {n : ℕ} (w : Wire n) : Prop :=
  ∃ paint : Ports n → Bool,
    (∀ i, paint (i, false) ≠ paint (i, true)) ∧
    (∀ i, paint (w.symm (i, false)) ≠ paint (w.symm (i, true))) ∧
    ∀ b, (contracted w paint b).Preconnected

private def paintPort {n : ℕ} (w : Wire n) (paint : Ports n → Bool)
    (x : Vertices n) : Bool :=
  if x.1 then paint (w.symm x.2) else paint x.2

private lemma paint_external {n : ℕ} (w : Wire n) (paint : Ports n → Bool) (x : Vertices n) :
    paintPort w paint (external w x) = paintPort w paint x := by
  rcases x with ⟨a, p⟩
  cases a <;> simp [paintPort, external]

private lemma within_square {n : ℕ} {w : Wire n} {c : Vertices n → Bool}
    (hsep : ∀ (a : Bool) (i : Fin n), c (a, i, false) ≠ c (a, i, true))
    (x y : Vertices n) (hi : x.2.1 = y.2.1) (hc : c x = c y) :
    (monochromatic (expansion w) c).Reachable x y := by
  rcases x with ⟨a, i, b⟩
  rcases y with ⟨a', j, b'⟩
  change i = j at hi
  subst j
  by_cases ha : a = a'
  · subst a'
    have hb : b = b' := by
      cases b <;> cases b' <;> first | rfl | exact False.elim (hsep a i hc) |
        exact False.elim (hsep a i hc.symm)
    subst b'
    exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    refine ⟨?_, hc⟩
    change (if a = a' then False else _)
    simp [ha]

private lemma bool_exists_of_ne (a b k : Bool) (h : a ≠ b) : a = k ∨ b = k := by
  cases a <;> cases b <;> cases k <;> simp_all

private lemma decomp_good {n : ℕ} {w : Wire n} (hd : Decomposes w) :
    ∃ c : Vertices n → Bool, GoodColoring (expansion w) c ∧
      (∀ a i, c (a, i, false) ≠ c (a, i, true)) := by
  obtain ⟨paint, hout, hin, hconn⟩ := hd
  let c := paintPort w paint
  have seps (a : Bool) (i : Fin n) : c (a, i, false) ≠ c (a, i, true) := by
    cases a
    · exact hout i
    · exact hin i
  have hsteps (b : Bool) (i j : Fin n)
      (h : (contracted w paint b).Adj i j) :
      ∃ x y : Vertices n, x.2.1 = i ∧ y.2.1 = j ∧ c x = b ∧ c y = b ∧
        (monochromatic (expansion w) c).Reachable x y := by
    have one (i j : Fin n) (h : coloredArc w paint b i j) :
        ∃ x y : Vertices n, x.2.1 = i ∧ y.2.1 = j ∧ c x = b ∧ c y = b ∧
          (monochromatic (expansion w) c).Reachable x y := by
      obtain ⟨p, hp, hq, hpaint⟩ := h
      let x : Vertices n := (false, p)
      refine ⟨x, external w x, hp, hq, hpaint, (paint_external w paint x).trans hpaint, ?_⟩
      exact SimpleGraph.Adj.reachable
        ⟨(adj_iff w _ _).mpr (Or.inr (Or.inr rfl)), (paint_external w paint x).symm⟩
    rcases h.2 with h | h
    · exact one i j h
    · obtain ⟨y, x, hy, hx, hyb, hxb, hp⟩ := one j i h
      exact ⟨x, y, hx, hy, hxb, hyb, hp.symm⟩
  refine ⟨c, ⟨?_, ?_⟩, seps⟩
  · intro x
    have hdiff : c (internal x false) ≠ c (internal x true) := seps _ _
    have choose (d : Bool) (hd : c x = c (internal x d))
        (ho : c x ≠ c (internal x (!d))) :
        ∃! y, (expansion w).Adj x y ∧ c x ≠ c y := by
      refine ⟨internal x (!d), ⟨?_, ho⟩, ?_⟩
      · apply (adj_iff w _ _).mpr
        cases d <;> simp
      · rintro y ⟨hy, hc⟩
        rcases (adj_iff w _ _).mp hy with rfl | rfl | rfl
        · cases d <;> first | rfl | exact False.elim (hc hd)
        · cases d <;> first | rfl | exact False.elim (hc hd)
        · exact False.elim (hc (paint_external w paint x).symm)
    rcases bool_exists_of_ne _ _ (c x) hdiff with h | h
    · exact choose false h.symm (h ▸ hdiff)
    · exact choose true h.symm (h ▸ hdiff.symm)
  · intro x y hxy
    have lift (b : Bool) (i j : Fin n)
        (h : (contracted w paint b).Reachable i j) :
        ∀ u v : Vertices n, u.2.1 = i → v.2.1 = j → c u = b → c v = b →
          (monochromatic (expansion w) c).Reachable u v := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl =>
          intro u v hu hv hub hvb
          exact within_square seps u v (hu.trans hv.symm) (hub.trans hvb.symm)
      | tail _ hadj ih =>
          intro u v hu hv hub hvb
          obtain ⟨s, t, hs, ht, hsb, htb, hst⟩ := hsteps b _ _ hadj
          exact (ih u s hu hs hub hsb).trans
            (hst.trans (within_square seps t v (ht.trans hv.symm) (htb.trans hvb.symm)))
    exact lift (c x) _ _ (hconn (c x) _ _) x y rfl rfl rfl hxy.symm


private lemma good_decomp {n : ℕ} {w : Wire n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : GoodColoring (expansion w) c)
    (hl : ∀ i, ∃ y : Vertices n, y.2.1 ≠ i ∧ c y = c (false, i, false)) :
    Decomposes w := by
  let paint : Ports n → Bool := fun p => c (false, p)
  have sep (i : Fin n) := split_square hw hc i (hl i)
  have extcol (x : Vertices n) : c (external w x) = c x := by
    rcases x with ⟨a, i, b⟩
    exact (sep i).2.2 a b
  have pc (x : Vertices n) : paintPort w paint x = c x := by
    rcases x with ⟨a, p⟩
    cases a
    · rfl
    · exact extcol (true, p)
  have project (b : Bool) (x y : Vertices n) (hx : c x = b)
      (h : (monochromatic (expansion w) c).Adj x y) :
      (contracted w paint b).Reachable x.2.1 y.2.1 := by
    change (expansion w).Adj x y ∧ c x = c y at h
    rcases (adj_iff w _ _).mp h.1 with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      refine ⟨(external_vertex_ne hw x).symm, ?_⟩
      rcases x with ⟨a, p⟩
      cases a
      · exact Or.inl ⟨p, rfl, rfl, hx⟩
      · exact Or.inr ⟨w.symm p, rfl, by simp,
          (extcol (true, p)).trans hx⟩
  refine ⟨paint, fun i => (sep i).1, ?_, ?_⟩
  · intro i
    change paintPort w paint (true, i, false) ≠ paintPort w paint (true, i, true)
    rw [pc, pc]
    exact (sep i).2.1
  · intro b i j
    have somePort (i : Fin n) : ∃ d : Bool, c (false, i, d) = b := by
      rcases bool_exists_of_ne _ _ b (sep i).1 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨d, hd⟩ := somePort i
    obtain ⟨e, he⟩ := somePort j
    have lift (x y : Vertices n) (h : (monochromatic (expansion w) c).Reachable x y) :
        c x = b → (contracted w paint b).Reachable x.2.1 y.2.1 := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact fun _ => SimpleGraph.Reachable.rfl
      | tail hxy hyz ih =>
          intro hx
          have hcol : ∀ u v, Relation.ReflTransGen (monochromatic (expansion w) c).Adj u v →
              c u = c v := by
            intro u v h
            induction h with
            | refl => rfl
            | tail _ hstep ih => exact ih.trans hstep.2
          exact (ih hx).trans (project b _ _ ((hcol _ _ hxy).symm.trans hx) hyz)
    exact lift (false, i, d) (false, j, e) (hc.reachable _ _ (hd.trans he.symm)) hd


private def TwoCycles {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ e : Fin 2 × Fin m ≃ V,
    ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j

private lemma card_cycle_neighbors {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ((SimpleGraph.cycleGraph m).neighborSet i).ncard = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_neighborSet]
  apply Set.ncard_pair
  intro he
  have h := SimpleGraph.cycleGraph_degree_three_le (v := i)
  rw [SimpleGraph.degree, SimpleGraph.cycleGraph_neighborFinset, he] at h
  simp at h

private lemma good_of_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcub : ∀ x, (G.neighborSet x).ncard = 3)
    {m : ℕ} (hm : 3 ≤ m) (e : Fin 2 × Fin m ≃ V)
    (he : ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j) :
    GoodColoring G (fun x => finTwoEquiv (e.symm x).1) := by
  let c : V → Bool := fun x => finTwoEquiv (e.symm x).1
  have col (b : Fin 2) (i : Fin m) : c (e (b, i)) = finTwoEquiv b := by simp [c]
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective x
    let keep : Set V := {y | G.Adj (e (b, i)) y ∧ c (e (b, i)) = c y}
    have kept : keep = (fun j => e (b, j)) '' (SimpleGraph.cycleGraph m).neighborSet i := by
      ext y
      obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective y
      simp [keep, col, Prod.mk.injEq]
      rintro rfl
      exact he _ _ _
    have hk : keep.ncard = 2 := by
      rw [kept, Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj (e.injective h)).2)]
      exact card_cycle_neighbors hm i
    have hsub : keep ⊆ G.neighborSet (e (b, i)) := fun _ h => h.1
    have hd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [hk, hcub] at hd
    have hcard : (G.neighborSet (e (b, i)) \ keep).ncard = 1 := by omega
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨z, ?_, ?_⟩
    · have hz' : z ∈ G.neighborSet (e (b, i)) \ keep := hz.symm ▸ Set.mem_singleton z
      exact ⟨hz'.1, fun h => hz'.2 ⟨hz'.1, h⟩⟩
    · intro y hy
      have hy' : y ∈ G.neighborSet (e (b, i)) \ keep := ⟨hy.1, fun h => hy.2 h.2⟩
      rw [hz] at hy'
      exact Set.mem_singleton_iff.mp hy'
  · intro x y hxy
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective y
    have bd := finTwoEquiv.injective ((col b i).symm.trans (hxy.trans (col d j)))
    subst d
    let f : SimpleGraph.cycleGraph m →g monochromatic G c :=
      ⟨fun k => e (b, k), fun {i j} h => ⟨(he b i j).mpr h, (col b i).trans (col b j).symm⟩⟩
    exact (SimpleGraph.cycleGraph_preconnected i j).map f

private lemma large_of_partition {n m : ℕ} (hn : 3 ≤ n)
    (e : Fin 2 × Fin m ≃ Vertices n)
    (i : Fin n) :
    ∃ y : Vertices n, y.2.1 ≠ i ∧
      finTwoEquiv (e.symm y).1 = finTwoEquiv (e.symm (false, i, false)).1 := by
  classical
  have hcard := Fintype.card_congr e
  simp at hcard
  have hm : 4 < m := by omega
  by_contra! h
  let b : Fin 2 := (e.symm (false, i, false)).1
  have hi (k : Fin m) : (e (b, k)).2.1 = i := by
    by_contra hne
    exact h _ hne (by simp [b])
  let f : Fin m → Bool × Bool := fun k => ((e (b, k)).1, (e (b, k)).2.2)
  have hf : Function.Injective f := by
    intro k l hkl
    have hh := Prod.mk.inj hkl
    have he : e (b, k) = e (b, l) :=
      Prod.ext hh.1 (Prod.ext ((hi k).trans (hi l).symm) hh.2)
    exact (Prod.mk.inj (e.injective he)).2
  have hle := Fintype.card_le_of_injective f hf
  simp at hle
  omega


private lemma degree_two_of_good {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V → Bool} (hc : GoodColoring G c) (hcub : ∀ x, (G.neighborSet x).ncard = 3)
    (b : Bool) (x : {v // c v = b}) :
    ((G.induce {v | c v = b}).neighborSet x).ncard = 2 := by
  let s : Set V := {y | G.Adj x.1 y ∧ c x.1 ≠ c y}
  obtain ⟨y, hy, hu⟩ := hc.outside x.1
  have hs : s = {y} := by
    ext z
    exact ⟨hu z, fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
  have hsub : s ⊆ G.neighborSet x.1 := fun _ h => h.1
  have hd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  have hsCard : s.ncard = 1 := by rw [hs, Set.ncard_singleton]
  rw [hsCard, hcub] at hd
  have heq : Subtype.val '' ((G.induce {v | c v = b}).neighborSet x) =
      G.neighborSet x.1 \ s := by
    ext z
    change (∃ u ∈ (G.induce {v | c v = b}).neighborSet x, u.1 = z) ↔
      G.Adj x.1 z ∧ ¬ (G.Adj x.1 z ∧ c x.1 ≠ c z)
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, fun h => h.2 (x.2.trans u.2.symm)⟩
    · rintro ⟨ha, hn⟩
      have hc' : c x.1 = c z := by
        by_contra h
        exact hn ⟨ha, h⟩
      exact ⟨⟨z, hc'.symm.trans x.2⟩, ha, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq]
  omega

private lemma color_preconnected {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : GoodColoring G c) (b : Bool) :
    (G.induce {v | c v = b}).Preconnected := by
  have lift (u v : V) (h : (monochromatic G c).Reachable u v) :
      ∀ hu : c u = b, ∀ hv : c v = b,
        (G.induce {v | c v = b}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun _ _ => SimpleGraph.Reachable.rfl
    | tail _ hstep ih =>
        intro hu hv
        exact (ih hu (hstep.2.trans hv)).trans (SimpleGraph.Adj.reachable hstep.1)
  intro u v
  exact lift _ _ (hc.reachable _ _ (u.2.trans v.2.symm)) u.2 v.2

/-- Admit an isomorphism with the standard cycle, using the cycle through a whole
connected component of a finite 2-regular graph. -/
private lemma cycle_labeling {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hc : G.Preconnected) (hd : ∀ v, (G.neighborSet v).ncard = 2) :
    ∃ m : ℕ, 3 ≤ m ∧ Fintype.card V = m ∧ Nonempty (SimpleGraph.cycleGraph m ≃g G) := by
  classical
  let : DecidableRel G.Adj := Classical.decRel _
  let x : V := Classical.choice inferInstance
  have hcyc : G.IsCycles := fun {v} _ => hd v
  let C := G.connectedComponentMk x
  have hx : x ∈ C.supp := (C.mem_supp_iff x).mpr rfl
  have hn : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hd]; decide)
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx hn
  have hs : ∀ v, v ∈ p.support := by
    intro v
    rw [← p.mem_verts_toSubgraph, hverts, C.mem_supp_iff]
    exact Quot.sound (hc v x)
  have htail : ∀ v, v ∈ p.support.tail := by
    intro v
    have ht := hs v
    rw [← SimpleGraph.Walk.cons_support_tail hp.not_nil] at ht
    rw [← p.support_tail_of_not_nil hp.not_nil]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact p.tail.end_mem_support
    · exact ht
  have hlen : Fintype.card V = p.length := by
    have heq : p.support.tail.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using htail)
    have hcard := congrArg Finset.card heq
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support] at hcard
    simp at hcard
    exact hcard.symm
  have emb := (SimpleGraph.cycleGraph_isContained_iff hp.three_le_length).mpr ⟨x, p, hp, rfl⟩
  obtain ⟨f⟩ := emb
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by simpa using hlen.symm⟩)
  have he (a b : Fin p.length) : G.Adj (e a) (e b) ↔ (SimpleGraph.cycleGraph p.length).Adj a b := by
    have hsub : e '' (SimpleGraph.cycleGraph p.length).neighborSet a ⊆ G.neighborSet (e a) := by
      rintro _ ⟨j, hj, rfl⟩
      exact f.toHom.map_adj hj
    have heq : e '' (SimpleGraph.cycleGraph p.length).neighborSet a = G.neighborSet (e a) := by
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [Set.ncard_image_of_injective _ e.injective, card_cycle_neighbors hp.three_le_length, hd]
    constructor
    · intro h
      have hb : e b ∈ G.neighborSet (e a) := h
      rw [← heq] at hb
      obtain ⟨j, hj, hjb⟩ := hb
      exact (e.injective hjb) ▸ hj
    · exact fun h => f.toHom.map_adj h
  exact ⟨p.length, hp.three_le_length, hlen, ⟨⟨e, he _ _⟩⟩⟩


private noncomputable def fiberEquiv {n : ℕ} {c : Vertices n → Bool}
    (hs : ∀ a i, c (a, i, false) ≠ c (a, i, true)) (b : Bool) :
    {x // c x = b} ≃ Bool × Fin n :=
  Equiv.ofBijective (fun x => (x.1.1, x.1.2.1)) (by
    constructor
    · rintro ⟨⟨a, i, d⟩, hd⟩ ⟨⟨a', i', d'⟩, hd'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have he : d = d' := by
        cases d <;> cases d' <;> first | rfl |
          exact False.elim (hs a i (hd.trans hd'.symm)) |
          exact False.elim (hs a i (hd'.trans hd.symm))
      subst d'
      rfl
    · rintro ⟨a, i⟩
      rcases bool_exists_of_ne _ _ b (hs a i) with h | h
      · exact ⟨⟨(a, i, false), h⟩, rfl⟩
      · exact ⟨⟨(a, i, true), h⟩, rfl⟩)

private lemma partition_of_decomp {n : ℕ} {w : Wire n} (hn : 3 ≤ n) (hw : Loopless w)
    (hd : Decomposes w) : TwoCycles (expansion w) := by
  classical
  obtain ⟨c, hc, hs⟩ := decomp_good hd
  have label (b : Fin 2) : Nonempty (SimpleGraph.cycleGraph (2 * n) ≃g
      (expansion w).induce {x | c x = finTwoEquiv b}) := by
    let e : (↑({x | c x = finTwoEquiv b} : Set (Vertices n))) ≃ Bool × Fin n :=
      fiberEquiv hs (finTwoEquiv b)
    let : Nonempty (↑({x | c x = finTwoEquiv b} : Set (Vertices n))) :=
      ⟨e.symm (false, ⟨0, by omega⟩)⟩
    have hcard : Fintype.card (↑({x | c x = finTwoEquiv b} : Set (Vertices n))) = 2 * n := by
      simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using Fintype.card_congr e
    obtain ⟨m, _, hm, hiso⟩ := cycle_labeling (color_preconnected hc (finTwoEquiv b))
      (degree_two_of_good hc (cubic hw) (finTwoEquiv b))
    have hm' := hcard.symm.trans hm
    rw [hm']
    exact hiso
  let f (b : Fin 2) := Classical.choice (label b)
  let g : Fin 2 × Fin (2 * n) → Vertices n := fun bi => (f bi.1 bi.2).1
  have col (b : Fin 2) (i : Fin (2 * n)) : c (g (b, i)) = finTwoEquiv b := (f b i).2
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      have hab : a = b := finTwoEquiv.injective ((col a i).symm.trans
        ((congrArg c h).trans (col b j)))
      subst b
      have hij : i = j := (f a).injective (Subtype.ext h)
      exact Prod.ext rfl hij
    · intro x
      let b := finTwoEquiv.symm (c x)
      have hx : c x = finTwoEquiv b := by simp [b]
      obtain ⟨i, hi⟩ := (f b).surjective ⟨x, hx⟩
      exact ⟨(b, i), congrArg Subtype.val hi⟩
  refine ⟨2 * n, by omega, Equiv.ofBijective g hg, ?_⟩
  intro b i j
  exact (f b).map_rel_iff

private lemma expansion_connected {n : ℕ} {w : Wire n} (hn : 3 ≤ n) (hd : Decomposes w) :
    (expansion w).Connected := by
  obtain ⟨c, hc, _⟩ := decomp_good hd
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨(false, ⟨0, by omega⟩, false)⟩⟩
  intro x y
  have hle : monochromatic (expansion w) c ≤ expansion w := fun _ _ h => h.1
  by_cases hxy : c x = c y
  · exact (hc.reachable x y hxy).mono hle
  · obtain ⟨z, ⟨hxz, hz⟩, _⟩ := hc.outside x
    have he : c z = c y := by
      rcases bool_exists_of_ne _ _ (c y) hz with h | h
      · exact False.elim (hxy h)
      · exact h
    exact hxz.reachable.trans ((hc.reachable z y he).mono hle)

private lemma expansion_iff {n : ℕ} {w : Wire n} (hn : 3 ≤ n) (hw : Loopless w) :
    TwoCycles (expansion w) ↔ Decomposes w := by
  constructor
  · rintro ⟨m, hm, e, he⟩
    exact good_decomp hw (good_of_two (cubic hw) hm e he) (large_of_partition hn e)
  · exact partition_of_decomp hn hw


open OMA.S_mo_156324

private lemma length_matrix {A B : Type*} (row : A → List B) (xs : List A) (n : ℕ)
    (h : ∀ x, (row x).length = n) : (xs.flatMap row).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h, ih, Nat.add_mul, Nat.add_comm]

private lemma length_encode {n : ℕ} (G : SimpleGraph (Fin n)) :
    (encodeGraph G).length = n * n := by
  classical
  unfold encodeGraph
  rw [length_matrix _ _ n (by simp), List.length_finRange]

private lemma rows_equal {A B : Type*} (f g : A → List B) (xs : List A)
    (hlen : ∀ x, (f x).length = (g x).length)
    (h : xs.flatMap f = xs.flatMap g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have hh := List.append_inj h (hlen a)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hh.1
      · exact ih hh.2 _ hx

private lemma encode_injective {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : encodeGraph G = encodeGraph H) : G = H := by
  classical
  unfold encodeGraph at h
  have rows := rows_equal _ _ _ (fun _ => by simp) h
  ext i j
  have hrow := rows i (List.mem_finRange i)
  have hbit := List.map_inj_left.mp hrow j (List.mem_finRange j)
  exact decide_eq_decide.mp hbit

private def vertexIndex (n : ℕ) : Vertices n ≃ Fin (4 * n) :=
  ((finTwoEquiv.symm.prodCongr ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm)).trans
    ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv)).trans
      (finProdFinEquiv.trans (finCongr (by omega)))

private noncomputable def expandedGraph {n : ℕ} (w : Wire n) : SimpleGraph (Fin (4 * n)) :=
  (expansion w).map (vertexIndex n)

private lemma recognition_expansion {n : ℕ} {w : Wire n} (hn : 3 ≤ n) (hw : Loopless w) :
    Recognition (encodeGraph (expandedGraph w)) ↔ Decomposes w := by
  let e := SimpleGraph.Iso.map (vertexIndex n) (expansion w)
  constructor
  · rintro ⟨k, G, hcode, _, _, m, hm, f, hf⟩
    have hlen := congrArg List.length hcode
    simp only [length_encode] at hlen
    have hk : k = 4 * n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (ne_of_lt (Nat.mul_self_lt_mul_self h)) hlen
      · exact (ne_of_gt (Nat.mul_self_lt_mul_self h)) hlen
    subst k
    have hg := encode_injective hcode
    subst G
    apply (expansion_iff hn hw).mp
    exact ⟨m, hm, f.trans e.symm.toEquiv,
      fun b i j => e.symm.map_rel_iff.trans (hf b i j)⟩
  · intro hd
    obtain ⟨m, hm, f, hf⟩ := (expansion_iff hn hw).mpr hd
    refine ⟨4 * n, expandedGraph w, rfl, e.connected_iff.mp (expansion_connected hn hd),
      ?_, m, hm, f.trans e.toEquiv, fun b i j => e.map_rel_iff.trans (hf b i j)⟩
    intro v
    have he : e '' (expansion w).neighborSet (e.symm v) =
        (expandedGraph w).neighborSet v := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h : (expandedGraph w).Adj (e (e.symm v)) (e y) := e.map_rel_iff.mpr hy
        simpa using h
      · intro h
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        exact e.symm.map_rel_iff.mpr h
    rw [← he, Set.ncard_image_of_injective _ e.injective]
    exact cubic hw _

private lemma not_recognition_nil : ¬ Recognition [] := by
  rintro ⟨n, G, hcode, _, _, m, hm, e, _⟩
  have hc := congrArg List.length hcode
  have he := Fintype.card_congr e
  simp [length_encode] at hc
  simp at he
  omega

/-- A permutation matrix on the ports. The two ports at a vertex are ordered
false then true, and vertices are in their natural order. -/
private noncomputable def encodeWire {n : ℕ} (w : Wire n) : List Bool :=
  let ports : List (Ports n) := (List.finRange n).flatMap (fun i => [(i, false), (i, true)])
  ports.flatMap fun p => ports.map fun q => decide (w p = q)

private def WireHamilton : List Bool → Prop := fun x =>
  ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Wire n, Loopless w ∧ encodeWire w = x ∧ Decomposes w

/-- A certificate lists the vertices in each cycle in cyclic order. -/
def H1 : Prop := InNP Recognition

/-- The port-table form of Bang-Jensen and Yeo's two directed Hamiltonian
cycles problem. Theorem 2.1 of their paper proves the usual complexity claim. -/
def H2 : Prop := NPHard WireHamilton

/-- Build the expansion's adjacency matrix from a valid wire table.
Malformed inputs, orders below three, and looped wires map to the empty word. -/
def H3 : Prop :=
  ∃ f : List Bool → List Bool, PolyTime id id f ∧
    (∀ (n : ℕ) (w : Wire n), 3 ≤ n → Loopless w →
      f (encodeWire w) = encodeGraph (expandedGraph w)) ∧
    (∀ x, (¬ ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Wire n, Loopless w ∧ encodeWire w = x) →
      f x = [])

def H4 : Prop :=
  ∀ f g : List Bool → List Bool, PolyTime id id f → PolyTime id id g →
    PolyTime id id (g ∘ f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_156324.main := by
  intro hnp hhard ⟨g, hg, hgood, hbad⟩ hcomp
  refine ⟨hnp, ?_⟩
  intro P hP
  obtain ⟨f, hf, hred⟩ := hhard P hP
  refine ⟨g ∘ f, hcomp f g hf hg, ?_⟩
  intro x
  rw [hred]
  change WireHamilton (f x) ↔ Recognition (g (f x))
  constructor
  · rintro ⟨n, hn, w, hw, he, h⟩
    rw [← he, hgood n w hn hw]
    exact (recognition_expansion hn hw).mpr h
  · intro h
    by_cases hv : ∃ n : ℕ, 3 ≤ n ∧ ∃ w : Wire n, Loopless w ∧ encodeWire w = f x
    · obtain ⟨n, hn, w, hw, he⟩ := hv
      refine ⟨n, hn, w, hw, he, (recognition_expansion hn hw).mp ?_⟩
      have hgCode := hgood n w hn hw
      rw [he] at hgCode
      rwa [hgCode] at h
    · exact False.elim (not_recognition_nil (hbad (f x) hv ▸ h))

end OMA.R_mo_156324_R1
