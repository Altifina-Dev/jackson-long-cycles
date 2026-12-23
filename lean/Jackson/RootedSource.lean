import Jackson.RootedSearch

/-!
# A strong set with at most two other exterior parents

Returns from the set can be continued via x and then the root. This
provides a unit of slack for restoring a missing parent. Two parents in
the additional set A require the extra inequality in display rt:common.
-/

namespace Jackson.Rooted

variable {V : Type*} {G : V → V → Prop} {S J A : Finset V}
variable {r x a u v : V} {p q : List V} {n C D : ℕ}

theorem enters (hs : Strong G S) (hr : r ∈ S) (hrj : r ∉ J)
    (sub : J ⊆ S) (hu : u ∈ J) : ∃ a ∈ S, a ∉ J ∧ ∃ v ∈ J, G a v := by
  obtain ⟨p, hp⟩ := hs r hr u (sub hu)
  obtain ⟨v, l, hl⟩ := hp.enter hu
  have hne : r ≠ v := fun he => hrj (he.symm ▸ hl.target)
  obtain ⟨a, q, rfl, hq, e, hno⟩ := hl.toPath.unsnoc hne
  refine ⟨a, hq.end_in, ?_, v, hl.target, e⟩
  intro ha
  have he := hl.only a (List.mem_append_left _ hq.end_mem) ha
  exact hno (he ▸ hq.end_mem)

/-- The source comparison uses only these hypotheses on the outside
parents. A may include vertices that send no arc into the set. -/
structure SmallBoundary (G : V → V → Prop) (S J A : Finset V) (r x u : V) : Prop where
  sub : J ⊆ S
  noroot : r ∉ J
  noparent : x ∉ J
  strong : Strong G J
  target : u ∈ J
  leave : ∃ q, Path G S u x (u :: q) ∧ r ∉ u :: q ∧ ∀ a ∈ q, a ∉ J
  size : A.card ≤ 2
  only : ∀ a ∈ S, ∀ v ∈ J, G a v → a ∈ J ∨ a = x ∨ a ∈ A
  reach : ∀ a ∈ A, (∃ v ∈ J, G a v) →
    ∃ p, Path G S r a p ∧ ∀ b ∈ p, b ∉ J
  common : ∀ v ∈ J, 2 ≤ (inNeighbors G A v).card →
    (∀ p, Path G J v u p → p.length + 3 ≤ (inNeighbors G S v).card) ∧
    (v = u → G x u → 5 ≤ (inNeighbors G S u).card)

theorem SmallBoundary.extra (s : SmallBoundary G S J A r x u)
    (h : Minimum G S r x D n C) (hp : Path G J v u p) :
    min D (p.length + 2) ≤ (inNeighbors G S v).card := by
  obtain ⟨q, hq, hr, hqj⟩ := s.leave
  have hd : List.Disjoint p q := fun a ha hm => hqj a hm (hp.inside a ha)
  have hnp : r ∉ p := fun hm => s.noroot (hp.inside r hm)
  have hno : r ∉ p ++ q :=
    fun hm => (List.mem_append.mp hm).elim hnp (fun he => hr (.tail _ he))
  have hv : v ≠ r := fun he => hnp (he ▸ hp.start_mem)
  have hret := ((hp.mono s.sub).continueTo hq hd).snoc h.root h.edge hno
  have hdeg := h.floor hv hret
  have hux : u ≠ x := fun he => s.noparent (he ▸ s.target)
  have hlen := hq.two_vertices hux
  simp only [List.length_append, List.length_cons, List.length_nil] at hdeg hlen
  omega

theorem SmallBoundary.four (s : SmallBoundary G S J A r x u)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) (e : G x u) :
    4 ≤ (inNeighbors G S u).card := by
  have hux : u ≠ x := fun he => s.noparent (he ▸ s.target)
  by_cases he : G u x
  · exact ((h.opposite u (s.sub s.target) x h.parent he e).resolve_left
      (fun z => hux z.1)).2
  obtain ⟨q, hq, hr, _⟩ := s.leave
  have hne : u ≠ r := fun e => s.noroot (e ▸ s.target)
  have hdeg := h.floor hne (hq.snoc h.root h.edge hr)
  obtain ⟨a, l, hl, hal, ea, _⟩ := hq.uncons hux
  have hlen := hal.two_vertices (fun e => he (e ▸ ea))
  rw [hl, List.length_append, List.length_singleton, List.length_cons] at hdeg
  have hlarge := h.toCounter.large hC
  omega

theorem SmallBoundary.loss (s : SmallBoundary G S J A r x u)
    (hv : v ∈ J) :
    (inNeighbors G A v).card ≤ 2 ∧
    (inNeighbors G S v).card ≤ (inNeighbors G J v).card + (inNeighbors G A v).card + 1 ∧
    (¬ G x v → (inNeighbors G S v).card ≤ (inNeighbors G J v).card +
      (inNeighbors G A v).card) := by
  classical
  have hsub : inNeighbors G A v ⊆ A := fun _ h => (mem_inNeighbors.mp h).1
  let U := inNeighbors G J v ∪ inNeighbors G A v
  have hu : U.card ≤ (inNeighbors G J v).card + (inNeighbors G A v).card :=
    Finset.card_union_le _ _
  have ha : ∀ a ∈ inNeighbors G S v, a ∈ U ∨ a = x := by
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    rcases s.only a ha v hv e with hj | he | hA
    · exact Or.inl (Finset.mem_union_left _ (mem_inNeighbors.mpr ⟨hj, e⟩))
    · exact Or.inr he
    · exact Or.inl (Finset.mem_union_right _ (mem_inNeighbors.mpr ⟨hA, e⟩))
  refine ⟨(Finset.card_le_card hsub).trans s.size, ?_, ?_⟩
  · have hs : inNeighbors G S v ⊆ insert x U :=
      fun a h => Finset.mem_insert.mpr (ha a h).symm
    exact (Finset.card_le_card hs).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hu 1))
  intro he
  have hs : inNeighbors G S v ⊆ U := by
    intro a h
    exact (ha a h).resolve_right (fun e => he (e ▸ (mem_inNeighbors.mp h).2))
  exact (Finset.card_le_card hs).trans hu

theorem SmallBoundary.internal (s : SmallBoundary G S J A r x u)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) :
    2 ≤ (inNeighbors G J u).card := by
  obtain ⟨h2, h1, h0⟩ := s.loss s.target
  have h3 := s.extra h (Path.singleton s.target)
  simp only [List.length_cons, List.length_nil] at h3
  have hl := h.toCounter.large hC
  by_cases htwo : 2 ≤ (inNeighbors G A u).card
  · have h4 := (s.common u s.target htwo).1 _ (Path.singleton s.target)
    simp only [List.length_cons, List.length_nil] at h4
    by_cases e : G x u
    · have h5 := (s.common u s.target htwo).2 rfl e
      omega
    · have := h0 e
      omega
  by_cases e : G x u
  · have := s.four h hC e
    omega
  · have := h0 e
    omega

theorem SmallBoundary.has_parent (s : SmallBoundary G S J A r x u)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) : ∃ v ∈ J, G x v := by
  classical
  by_contra hn
  let T := J.filter (fun v => 0 < (inNeighbors G A v).card)
  have ht : T.Nonempty := by
    obtain ⟨a, ha, hna, v, hv, e⟩ := enters h.strong h.root s.noroot s.sub s.target
    have haA := ((s.only a ha v hv e).resolve_left hna).resolve_left
      (fun he => hn ⟨v, hv, he ▸ e⟩)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, Finset.card_pos.mpr
      ⟨a, mem_inNeighbors.mpr ⟨haA, e⟩⟩⟩⟩
  refine h.restore_parent (j := 0) h.lower s.sub s.noroot s.noparent s.strong s.target ht
    (Finset.filter_subset _ _) ?_ (s.internal h hC) ?_
  · intro v hv
    obtain ⟨hv, hpos⟩ := Finset.mem_filter.mp hv
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    obtain ⟨p, hp, miss⟩ := s.reach a ha ⟨v, hv, e⟩
    exact ⟨a, p, hp, miss, hp.positive, e⟩
  · intro v p _ hp
    have hv := hp.start_in
    obtain ⟨htwo, _, hzero⟩ := s.loss hv
    have hle := hzero (fun e => hn ⟨v, hv, e⟩)
    have hbound := s.extra h hp
    by_cases hpos : 0 < (inNeighbors G A v).card
    · have hvt : v ∈ T := Finset.mem_filter.mpr ⟨hv, hpos⟩
      rw [ite_eq_left hvt]
      by_cases h2 : 2 ≤ (inNeighbors G A v).card
      · have := (s.common v hv h2).1 p hp
        omega
      omega
    omega

theorem SmallBoundary.intercepts (s : SmallBoundary G S J A r x u)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) (hp : Path G S r x p) :
    ∃ z ∈ p, z ∈ J := by
  classical
  by_contra hn
  have hl := h.toCounter.large hC
  have len : 3 ≤ p.length := by
    obtain ⟨a, q, rfl, hq, e, _⟩ := hp.uncons h.distinct.symm
    have hne : a ≠ x := fun he => h.noBack (he ▸ e)
    have hlen := hq.two_vertices hne
    rw [List.length_cons]
    omega
  obtain ⟨v, hv, e⟩ := s.has_parent h hC
  have ht : (outNeighbors G J x).Nonempty := ⟨v, mem_outNeighbors.mpr ⟨hv, e⟩⟩
  refine h.restore_parent (j := 1) (by omega) s.sub s.noroot s.noparent s.strong s.target ht
    (fun _ hm => (mem_outNeighbors.mp hm).1) ?_ (s.internal h hC) ?_
  · intro v hv
    exact ⟨x, p, hp, fun z hz hj => hn ⟨z, hz, hj⟩, len, (mem_outNeighbors.mp hv).2⟩
  · intro w q _ hq
    have hw := hq.start_in
    obtain ⟨htwo, hone, hzero⟩ := s.loss hw
    have hbound := s.extra h hq
    have hle : (inNeighbors G S w).card ≤ (inNeighbors G J w).card +
        (if w ∈ outNeighbors G J x then 1 else 0) + (inNeighbors G A w).card := by
      split
      · omega
      next hn =>
        have := hzero (fun e => hn (mem_outNeighbors.mpr ⟨hw, e⟩))
        omega
    by_cases h2 : 2 ≤ (inNeighbors G A w).card
    · have := (s.common w hw h2).1 q hq
      omega
    omega

theorem SmallBoundary.single (s : SmallBoundary G S J A r x u)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) (he : A = {a})
    (send : ∃ v ∈ J, G a v) (hp : Path G S r a p) (miss : ∀ b ∈ p, b ∉ J) :
    p.length ≤ 2 := by
  classical
  subst A
  by_contra hn
  have hl := h.toCounter.large hC
  obtain ⟨v, hv, e⟩ := send
  have ht : (outNeighbors G J a).Nonempty := ⟨v, mem_outNeighbors.mpr ⟨hv, e⟩⟩
  refine h.restore_parent (j := 1) (by omega) s.sub s.noroot s.noparent s.strong s.target ht
    (fun _ hm => (mem_outNeighbors.mp hm).1) ?_ (s.internal h hC) ?_
  · intro w hw
    exact ⟨a, p, hp, miss, by omega, (mem_outNeighbors.mp hw).2⟩
  · intro w q _ hq
    have hw := hq.start_in
    have hle := (s.loss hw).2.1
    have hbound := s.extra h hq
    have hcount : (inNeighbors G {a} w).card ≤ if w ∈ outNeighbors G J a then 1 else 0 := by
      split
      · have sub : inNeighbors G {a} w ⊆ {a} := fun _ h => (mem_inNeighbors.mp h).1
        simpa using Finset.card_le_card sub
      next hn =>
        have hem : inNeighbors G {a} w = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro b hb
          obtain ⟨hm, e⟩ := mem_inNeighbors.mp hb
          exact hn (mem_outNeighbors.mpr ⟨hw, Finset.mem_singleton.mp hm ▸ e⟩)
        simp [hem]
    omega

end Jackson.Rooted
