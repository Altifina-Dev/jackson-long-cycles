import Jackson.RootedSource

/-!
# Access from the root after a single deletion

Suppose a source among the unreached vertices has the deleted vertex a
as its sole possible outside parent. If the source contains x and a does
not send to x, keep the source and root the smaller graph at a. In the
other cases the small-boundary comparison forbids such a source.
-/

namespace Jackson.Rooted

variable {V : Type*} {G : V → V → Prop} {S I J : Finset V}
variable {r x a u v : V} {p q : List V} {n C D : ℕ}

def reroot (G : V → V → Prop) (a x : V) : V → V → Prop :=
  fun i j => (G i j ∧ j ≠ a) ∨ (i = x ∧ j = a)

theorem reroot_path (hp : Path (reroot G a x) S u v p) (hno : a ∉ p) :
    Path G S u v p :=
  hp.change_arcs (fun _ _ _ hm _ e =>
    (e.resolve_right (fun he => hno (he.2 ▸ hm))).1)

variable [DecidableEq V]

theorem Minimum.reroot_smaller (h : Minimum G S r x D n C)
    (ha : a ∈ S) (har : a ≠ r) (sub : I ⊆ S) (hs : Strong G I)
    (hr : r ∉ I) (hai : a ∉ I) (hx : x ∈ I) (hax : ¬ G a x)
    (only : ∀ b ∈ S, ∀ v ∈ I, G b v → b ∈ I ∨ b = a)
    (hp : Path G S r a p) (miss : ∀ b ∈ p, b ∉ I) : False := by
  let H := reroot G a x
  let T := insert a I
  have his : I ⊆ T := fun _ h => Finset.mem_insert_of_mem h
  have hsub : T ⊆ S := Finset.insert_subset_iff.mpr ⟨ha, sub⟩
  have hrt : r ∉ T := fun hm => (Finset.mem_insert.mp hm).elim har.symm hr
  have hxa : x ≠ a := fun e => hai (e ▸ hx)
  have hat : a ∈ T := Finset.mem_insert_self _ _
  have hh : ∀ b ∈ T, H b a → b = x := fun b _ e =>
    (e.resolve_left (fun h => h.2 rfl)).1
  have deg : ∀ v ∈ I, inNeighbors H T v = inNeighbors G S v := by
    intro v hv
    have hva : v ≠ a := fun e => hai (e ▸ hv)
    ext b
    simp only [mem_inNeighbors]
    constructor
    · rintro ⟨hb, e⟩
      exact ⟨hsub hb, (e.resolve_right (fun he => hva he.2)).1⟩
    rintro ⟨hb, e⟩
    exact ⟨Finset.mem_insert.mpr (only b hb v hv e).symm, .inl ⟨e, hva⟩⟩
  have base : Base H T a x D := by
    refine ⟨hat, his hx, hxa, .inr ⟨rfl, rfl⟩, ?_, hh, by rw [deg x hx, h.two],
      ?_, ?_, ?_, ?_⟩
    · exact fun e => hax (e.resolve_right (fun he => hxa he.2)).1
    · intro b hb e
      rcases e with ⟨e, _⟩ | ⟨he, he'⟩
      · exact h.noLoop b (hsub hb) e
      exact hxa (he.symm.trans he')
    · intro b hb c hc e e'
      have hba : b ≠ a := by
        rintro rfl
        have he := hh c hc e'
        exact hax (he ▸ (e.resolve_right (fun he' => hxa (he.symm.trans he'.2))).1)
      have hca : c ≠ a := by
        rintro rfl
        have he := hh b hb e
        exact hax (he ▸ (e'.resolve_right (fun he' => hxa (he.symm.trans he'.2))).1)
      rw [deg b ((Finset.mem_insert.mp hb).resolve_left hba),
        deg c ((Finset.mem_insert.mp hc).resolve_left hca)]
      exact h.opposite b (hsub hb) c (hsub hc)
        (e.resolve_right (fun he => hca he.2)).1 (e'.resolve_right (fun he => hba he.2)).1
    · intro v q hva hq
      have hvi := (Finset.mem_insert.mp hq.start_in).resolve_left hva
      rw [deg v hvi]
      obtain ⟨b, l, rfl, hl, e, hno⟩ := hq.unsnoc hva
      have he := hh b hl.end_in e
      subst b
      have fresh : r ∉ l := fun hm => hrt (hl.inside r hm)
      have hvr : v ≠ r := fun he => hr (he ▸ hvi)
      have hf := h.floor hvr (((reroot_path hl hno).mono hsub).snoc h.root h.edge fresh)
      simpa only [List.length_append, List.length_singleton] using hf
    · intro v hv
      rcases Finset.mem_insert.mp hv with he | hvi
      · subst v
        exact ⟨_, Path.singleton hat⟩
      obtain ⟨b, hbs, hbi, w, hw, e⟩ := enters h.strong h.root hr sub hx
      have he := (only b hbs w hw e).resolve_left hbi
      subst b
      obtain ⟨l, hl⟩ := hs w hw v hvi
      have hf : a ∉ l := fun hm => hai (hl.inside a hm)
      have h' := (hl.mono his).cons hat e hf
      exact ⟨_, h'.change_arcs (fun _ _ _ _ hne e => .inl ⟨e, hne⟩)⟩
  have short : ∀ ⦃v q⦄, Path H T a v q → q.length + C + 40 ≤ 2 * D := by
    intro v q hq
    by_cases hav : a = v
    · subst v
      rw [hq.same_ends]
      exact (show 1 + C + 40 ≤ 2 * D from h.short (Path.singleton h.root))
    obtain ⟨b, l, rfl, hl, e, hno⟩ := hq.uncons hav
    have e' := (e.resolve_right (fun he => hno (he.2 ▸ hl.start_mem))).1
    have hd : List.Disjoint p l := by
      intro z hz hm
      exact miss z hz ((Finset.mem_insert.mp (hl.inside z hm)).resolve_left
        (fun he => hno (he ▸ hm)))
    have hlen := h.short (hp.append ((reroot_path hl hno).mono hsub) e' hd)
    have := hp.positive
    rw [List.length_append] at hlen
    rw [List.length_cons]
    omega
  have hc : Counter H (ancestors H T a) a x D n C :=
    ⟨base.trim, h.lower, h.upper, fun _ _ hq => short (hq.mono (fun _ hm =>
      (mem_ancestors.mp hm).1))⟩
  have hs' : ancestors H T a ⊆ S.erase r := by
    intro w hw
    have hw' := (mem_ancestors.mp hw).1
    exact Finset.mem_erase.mpr ⟨fun e => hrt (e ▸ hw'), hsub hw'⟩
  exact (not_le_of_gt (Finset.card_erase_lt_of_mem h.root))
    ((h.order hc).trans (Finset.card_le_card hs'))

theorem single_boundary (sub : J ⊆ S) (hr : r ∉ J) (hx : x ∉ J)
    (hs : Strong G J) (hu : u ∈ J)
    (leave : Path G (S.erase r) u x (u :: q)) (off : ∀ b ∈ q, b ∉ J)
    (parents : ∀ b ∈ S, ∀ v ∈ J, G b v → b ∈ J ∨ b = x ∨ b = a)
    (hp : Path G S r a p) (miss : ∀ b ∈ p, b ∉ J) :
    SmallBoundary G S J {a} r x u := by
  have hno : r ∉ u :: q := fun hm =>
    (Finset.mem_erase.mp (leave.inside r hm)).1 rfl
  refine ⟨sub, hr, hx, hs, hu, ⟨q, leave.mono (Finset.erase_subset _ _), hno, off⟩,
    by simp, ?_, ?_, ?_⟩
  · intro b hb v hv e
    simpa using parents b hb v hv e
  · intro b hb _
    have he := Finset.mem_singleton.mp hb
    exact he.symm ▸ (show ∃ l, Path G S r a l ∧ ∀ c ∈ l, c ∉ J from ⟨p, hp, miss⟩)
  · intro v _ h2
    have hsub : inNeighbors G {a} v ⊆ {a} := fun _ h => (mem_inNeighbors.mp h).1
    have hle := h2.trans (Finset.card_le_card hsub)
    simp at hle

/-- In the case x belongs to the unreached source, the other parent of x
is inside it. Choosing a source there removes the root from the list of
possible exterior parents before the small-boundary comparison. -/
theorem Minimum.no_blocked_source (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (har : a ≠ r) (sub : I ⊆ S) (hne : I.Nonempty) (hs : Strong G I)
    (hr : r ∉ I) (hai : a ∉ I)
    (only : ∀ b ∈ S, ∀ v ∈ I, G b v → b ∈ I ∨ b = a) : False := by
  obtain ⟨p, hp⟩ := h.reaches a ha
  have miss := hp.avoids_region hr only
  by_cases hx : x ∈ I
  · by_cases hax : G a x
    · obtain ⟨t, ht, hta⟩ := Finset.exists_mem_ne (show 1 < (inNeighbors G S x).card
        by rw [h.two]; decide) a
      obtain ⟨hts, et⟩ := mem_inNeighbors.mp ht
      have hti := (only t hts x hx et).resolve_right hta
      have htx : t ≠ x := fun he => h.noLoop x h.parent (he ▸ et)
      obtain ⟨J, ⟨v, hv⟩, hj, hjstrong, hclosed, reach⟩ :=
        exists_source_to G (Finset.mem_erase.mpr ⟨htx, hti⟩)
      have hji : J ⊆ I := hj.trans (Finset.erase_subset _ _)
      have hxj : x ∉ J := fun h => (Finset.mem_erase.mp (hj h)).1 rfl
      have htsub : I.erase x ⊆ S.erase r := by
        intro b hb
        have hbi := (Finset.mem_erase.mp hb).2
        exact Finset.mem_erase.mpr ⟨fun e => hr (e ▸ hbi), sub hbi⟩
      obtain ⟨l, hl⟩ := reach v hv
      have hxnot : x ∉ l := fun hm => (Finset.mem_erase.mp (hl.inside x hm)).1 rfl
      have hxr := Finset.mem_erase.mpr ⟨h.distinct, h.parent⟩
      obtain ⟨u, hu, q, hq, off⟩ := ((hl.mono htsub).snoc hxr et hxnot).depart hv
      have parents : ∀ b ∈ S, ∀ w ∈ J, G b w → b ∈ J ∨ b = x ∨ b = a := by
        intro b hb w hw e
        rcases only b hb w (hji hw) e with hbi | he
        · by_cases hbx : b = x
          · exact .inr (.inl hbx)
          exact .inl (hclosed b (Finset.mem_erase.mpr ⟨hbx, hbi⟩) w hw e)
        exact .inr (.inr he)
      have sb := single_boundary (hji.trans sub) (fun h => hr (hji h)) hxj hjstrong hu hq
        off parents hp (fun b hb hm => miss b hb (hji hm))
      obtain ⟨b, hb, hjb⟩ :=
        sb.intercepts h hC (hp.snoc h.parent hax (fun hm => miss x hm hx))
      rcases List.mem_append.mp hb with hm | hm
      · exact miss b hm (hji hjb)
      exact hxj (List.mem_singleton.mp hm ▸ hjb)
    exact h.reroot_smaller ha har sub hs hr hai hx hax only hp miss
  obtain ⟨v, hv⟩ := hne
  obtain ⟨l, hl⟩ := h.strong v (sub hv) r h.root
  obtain ⟨b, s, _, hvs, e, hno⟩ := hl.unsnoc (fun he => hr (he ▸ hv))
  have he := h.only b hvs.end_in e
  subst b
  have hl' : Path G (S.erase r) v x s := by
    refine { hvs with inside := ?_ }
    intro w hw
    exact Finset.mem_erase.mpr ⟨fun e => hno (e ▸ hw), hvs.inside w hw⟩
  obtain ⟨u, hu, q, hq, off⟩ := hl'.depart hv
  have sb := single_boundary sub hr hx hs hu hq off
    (fun b hb w hw e => (only b hb w hw e).imp_right Or.inr) hp miss
  obtain ⟨w, hw, e⟩ := sb.has_parent h hC
  have hxa := (only x h.parent w hw e).resolve_left hx
  subst a
  obtain ⟨z, hz, hzi⟩ := sb.intercepts h hC hp
  exact miss z hz hzi

/-- Deleting any one nonroot vertex leaves the root able to reach
every remaining vertex. -/
theorem Minimum.access (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (har : a ≠ r) (hv : v ∈ S.erase a) :
    ∃ p, Path G (S.erase a) r v p := by
  classical
  by_contra hn
  let U := (S.erase a).filter (fun w => ¬ ∃ p, Path G (S.erase a) r w p)
  have hU : U.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, hn⟩⟩
  obtain ⟨I, hi, hsub, hs, closed⟩ := exists_source G hU
  have sub : I ⊆ S.erase a := hsub.trans (Finset.filter_subset _ _)
  have hr : r ∉ I := fun hm =>
    (Finset.mem_filter.mp (hsub hm)).2 ⟨_, Path.singleton (sub hm)⟩
  refine h.no_blocked_source hC ha har (sub.trans (Finset.erase_subset _ _)) hi hs hr
    (fun hm => (Finset.mem_erase.mp (sub hm)).1 rfl) ?_
  intro b hb w hw e
  by_cases hba : b = a
  · exact Or.inr hba
  refine Or.inl (closed b (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hba, hb⟩, ?_⟩) w hw e)
  rintro ⟨p, hp⟩
  exact (Finset.mem_filter.mp (hsub hw)).2 (hp.reach_snoc (sub hw) e)

end Jackson.Rooted
