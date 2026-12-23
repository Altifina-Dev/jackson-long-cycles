import Jackson.RootedChildren

/-!
# A source after removing r and x

Every source contains all the children of the root. If vertices remain
outside, a source among those vertices must receive arcs from two
different senders in the first source. This will allow a change of both
parents of x in a smaller graph.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S J B : Finset V}
variable {r x a u v : V} {p q : List V} {n C D : ℕ}

def fieldSet (S : Finset V) (r x : V) := (S.erase r).erase x

theorem mem_field : a ∈ fieldSet S r x ↔ a ∈ S ∧ a ≠ r ∧ a ≠ x := by
  simp only [fieldSet, Finset.mem_erase]
  exact ⟨fun h => ⟨h.2.2, h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, h.1⟩⟩

structure FieldSource (G : V → V → Prop) (S J : Finset V) (r x : V) : Prop where
  nonempty : J.Nonempty
  sub : J ⊆ S
  noroot : r ∉ J
  noparent : x ∉ J
  strong : Strong G J
  closed : ∀ a ∈ S, ∀ b ∈ J, G a b → a ∈ J ∨ a = x ∨ a = r

theorem Base.field_parent (h : Base G S r x D) (ha : a ∈ inNeighbors G S x) :
    a ∈ fieldSet S r x := by
  obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
  exact mem_field.mpr ⟨ha, fun he => h.noBack (he ▸ e),
    fun he => h.noLoop x h.parent (he ▸ e)⟩

theorem Base.field_nonempty (h : Base G S r x D) : (fieldSet S r x).Nonempty := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (inNeighbors G S x).card by rw [h.two]; decide)
  exact ⟨v, h.field_parent hv⟩

theorem Base.source (h : Base G S r x D) : ∃ J, FieldSource G S J r x := by
  obtain ⟨J, hj, sub, hs, closed⟩ := exists_source G h.field_nonempty
  refine ⟨J, hj, fun _ h => (mem_field.mp (sub h)).1,
    fun h => (mem_field.mp (sub h)).2.1 rfl, fun h => (mem_field.mp (sub h)).2.2 rfl,
    hs, ?_⟩
  intro a ha b hb e
  by_cases hx : a = x
  · exact .inr (.inl hx)
  by_cases hr : a = r
  · exact .inr (.inr hr)
  exact .inl (closed a (mem_field.mpr ⟨ha, hr, hx⟩) b hb e)

theorem Aux.to_parent (h : Aux G S r x D) (hv : v ∈ S) (hne : v ≠ r) :
    ∃ p, Path G (S.erase r) v x p := by
  obtain ⟨p, hp⟩ := h.strong v hv r h.root
  obtain ⟨b, q, _, hq, e, hno⟩ := hp.unsnoc hne
  have he := h.only b hq.end_in e
  subst b
  exact ⟨q, { hq with inside := fun w hw =>
    Finset.mem_erase.mpr ⟨fun e => hno (e ▸ hw), hq.inside w hw⟩ }⟩

theorem Aux.depart_parent (h : Aux G S r x D) (hs : B ⊆ S)
    (hr : r ∉ B) (hb : B.Nonempty) :
    ∃ u ∈ B, ∃ q, Path G (S.erase r) u x (u :: q) ∧ ∀ b ∈ q, b ∉ B := by
  obtain ⟨v, hv⟩ := hb
  obtain ⟨p, hp⟩ := h.to_parent (hs hv) (fun e => hr (e ▸ hv))
  exact hp.depart hv

theorem FieldSource.avoid (s : FieldSource G S J r x)
    (hp : Path G (S.erase r) a x p) (ha : a ∉ J) :
    ∀ b ∈ p, b ∉ J := by
  apply hp.propagate (fun w => w ∉ J) ha
  intro b hb c _ e hbx hbj hc
  obtain ⟨hbr, hbs⟩ := Finset.mem_erase.mp hb
  exact (s.closed b hbs c hc e).elim hbj (fun h => h.elim hbx hbr)

theorem FieldSource.children (s : FieldSource G S J r x)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) (ha : a ∈ S) (e : G r a) : a ∈ J := by
  by_contra hn
  obtain ⟨u, hu, q, hq, off⟩ := h.toAux.depart_parent s.sub s.noroot s.nonempty
  have sb := single_boundary s.sub s.noroot s.noparent s.strong hu hq off s.closed
    (Path.singleton h.root) (by simpa using s.noroot)
  have har : a ≠ r := fun he => h.noLoop r h.root (he ▸ e)
  obtain ⟨p, hp⟩ := h.toAux.to_parent ha har
  have hno : r ∉ p := fun hm => (Finset.mem_erase.mp (hp.inside r hm)).1 rfl
  obtain ⟨b, hb, hbj⟩ := sb.intercepts h hC ((hp.mono (Finset.erase_subset _ _)).cons h.root e hno)
  rcases List.mem_cons.mp hb with he | hb
  · exact s.noroot (he ▸ hbj)
  exact s.avoid hp hn b hb hbj

theorem FieldSource.long_approach (s : FieldSource G S J r x)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) (ha : a ∈ J) :
    ∃ p, Path G S r a p ∧ 3 ≤ p.length ∧ ∀ b ∈ p, b = r ∨ b ∈ J := by
  obtain ⟨p, hp⟩ := h.reaches x h.parent
  obtain ⟨b, q, _, hq, eb, _⟩ := hp.uncons h.distinct.symm
  have pick : ∃ c ∈ J, G r c ∧ c ≠ a := by
    by_cases hba : b = a
    · obtain ⟨c, hc, ec, e⟩ := (h.children hC hq.start_in eb).2
      exact ⟨c, s.children h hC hc ec, ec,
        fun he => h.noLoop b hq.start_in ((he.trans hba.symm) ▸ e)⟩
    exact ⟨b, s.children h hC hq.start_in eb, eb, hba⟩
  obtain ⟨c, hc, e, hne⟩ := pick
  obtain ⟨l, hl⟩ := s.strong c hc a ha
  have hno : r ∉ l := fun hm => s.noroot (hl.inside r hm)
  refine ⟨_, (hl.mono s.sub).cons h.root e hno, ?_, ?_⟩
  · rw [List.length_cons]
    exact Nat.succ_le_succ (hl.two_vertices hne)
  exact fun b hb => (List.mem_cons.mp hb).imp_right (hl.inside b)

def Sends (G : V → V → Prop) (S J : Finset V) (r x a : V) : Prop :=
  ∃ v ∈ fieldSet S r x, v ∉ J ∧ G a v

theorem FieldSource.another_sender (s : FieldSource G S J r x)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (outside : ∃ v ∈ fieldSet S r x, v ∉ J) (ha : a ∈ J) :
    ∃ b ∈ J, b ≠ a ∧ Sends G S J r x b := by
  by_contra hn
  obtain ⟨v, hv, hnv⟩ := outside
  have hi : (fieldSet S r x \ J).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hv, hnv⟩⟩
  obtain ⟨B, ⟨w, hw⟩, sub, hstrong, closed⟩ := exists_source G hi
  have sb : B ⊆ S := fun _ h => (mem_field.mp (Finset.mem_sdiff.mp (sub h)).1).1
  have hr : r ∉ B := fun h =>
    (mem_field.mp (Finset.mem_sdiff.mp (sub h)).1).2.1 rfl
  have hx : x ∉ B := fun h =>
    (mem_field.mp (Finset.mem_sdiff.mp (sub h)).1).2.2 rfl
  have hb : ∀ b ∈ B, b ∉ J := fun _ h => (Finset.mem_sdiff.mp (sub h)).2
  have parents : ∀ b ∈ S, ∀ c ∈ B, G b c → b ∈ B ∨ b = x ∨ b = a := by
    intro b hbs c hc e
    by_cases hbx : b = x
    · exact .inr (.inl hbx)
    have hbr : b ≠ r := fun he => hb c hc (s.children h hC (sb hc) (he ▸ e))
    by_cases hbj : b ∈ J
    · have hba : b = a := by
        by_contra hba
        exact hn ⟨b, hbj, hba, c, (Finset.mem_sdiff.mp (sub hc)).1, hb c hc, e⟩
      exact .inr (.inr hba)
    exact .inl (closed b (Finset.mem_sdiff.mpr
      ⟨mem_field.mpr ⟨hbs, hbr, hbx⟩, hbj⟩) c hc e)
  obtain ⟨u, hu, q, hq, off⟩ := h.toAux.depart_parent sb hr ⟨w, hw⟩
  obtain ⟨p, hp, len, inn⟩ := s.long_approach h hC ha
  have miss : ∀ b ∈ p, b ∉ B := by
    intro b hbp hbb
    exact (inn b hbp).elim (fun e => hr (e ▸ hbb)) (hb b hbb)
  have bound := single_boundary sb hr hx hstrong hu hq off parents hp miss
  have send : ∃ b ∈ B, G a b := by
    obtain ⟨l, hl⟩ := h.access hC h.parent h.distinct
      (Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hw), sb hw⟩)
    obtain ⟨b, l', he⟩ := hl.enter hw
    obtain ⟨c, t, rfl, ht, ec, hno⟩ := he.toPath.unsnoc (fun e => hr (e.symm ▸ he.target))
    have hcb : c ∉ B := fun hm =>
      hno (he.only c (List.mem_append_left _ ht.end_mem) hm ▸ ht.end_mem)
    obtain ⟨hcx, hcs⟩ := Finset.mem_erase.mp ht.end_in
    have hca := ((parents c hcs b he.target ec).resolve_left hcb).resolve_left hcx
    exact ⟨b, he.target, hca ▸ ec⟩
  have := bound.single h hC rfl send hp miss
  omega

theorem FieldSource.two_senders (s : FieldSource G S J r x)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (outside : ∃ v ∈ fieldSet S r x, v ∉ J) :
    ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ Sends G S J r x a ∧ Sends G S J r x b := by
  obtain ⟨v, hv⟩ := s.nonempty
  obtain ⟨a, ha, _, sa⟩ := s.another_sender h hC outside hv
  obtain ⟨b, hb, hba, sb⟩ := s.another_sender h hC outside ha
  exact ⟨a, ha, b, hb, hba.symm, sa, sb⟩

end Jackson.Rooted
