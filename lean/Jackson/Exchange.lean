import Jackson.Reserve

/-! Exchange the middle of a longest path in the first class,
then use both copies of the middle in a longer path. -/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S A : Finset V}
  {x y z u v : V} {p q r : List V} {a b d i j l : ℕ} {α β : V → ℕ}

structure Extremal (G : V → V → Prop) (S : Finset V) (α β : V → ℕ)
    (a b : ℕ) (x y : V) (p : List V) : Prop where
  path : Path G S x y p
  start : α x = a
  finish : β y = b
  best : ∀ ⦃u v r⦄, Path G S u v r → α u = a → β v = b → r.length ≤ p.length

structure Cut (G : V → V → Prop) (S A : Finset V) (α β : V → ℕ)
    (a b d l j : ℕ) (p : List V) : Prop where
  first : 0 < l
  middle : l < j
  last : j < p.length
  tail : b + (p.length - j) ≤ d
  size : A.card = j - l
  sub : A ⊆ S
  dis : ∀ z ∈ A, z ∉ p
  tour : Nonempty (Tour G A)
  initial : ∀ z ∈ A, α z = a
  terminal : ∀ z ∈ A, β z = b
  left : ∀ z ∈ A, ∀ i (hi : i < p.length), i < l → G p[i] z
  right : ∀ z ∈ A, ∀ i (hi : i < p.length), j ≤ i → G z p[i]

structure Setting (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (a b d : ℕ) : Prop where
  orient : Oriented G
  strong : Strong G S
  positive : 0 < d
  ha : 0 < a
  hb : 0 < b
  hi : ∀ x ∈ S, α x ≤ a
  hout : ∀ x ∈ S, β x ≤ b
  charged : Charged G S α β d
  full : Full G S β d
  minimal : Minimum G d S.card

theorem Setting.cut (h : Setting G S α β a b d) (e : Extremal G S α β a b x y p)
    (hz : z ∈ S) (miss : z ∉ p) : ∃ A l j, z ∈ A ∧ Cut G S A α β a b d l j p := by
  classical
  obtain ⟨F, D, he, hα, hβ, ha, hb, hN⟩ :=
    h.charged.select h.orient h.ha h.hb h.hi h.hout e.path e.start e.finish
      (fun _ _ _ hp hx hy _ => e.best hp hx hy)
  have hc : Charged G S D.α D.β d := by rw [hα, hβ]; exact h.charged
  have hz' : z ∈ D.remainder := D.mem_remainder.mpr ⟨hz, he.symm ▸ miss⟩
  have full : ∀ u ∈ D.remainder, d ≤ (outNeighbors G S u).card + D.β u := by
    rw [hβ]
    exact fun u hu => h.full u (D.sub hu)
  obtain ⟨A, k, hzA, reg⟩ := D.part hc hN h.minimal h.positive h.strong
    Subset.rfl (fun _ _ _ hu _ => hu) full hz'
  have max : ∀ ⦃r⦄, Path G S D.u D.v r → r.length ≤ F.m := by
    intro r hr
    rw [← D.len, he]
    apply e.best hr
    · rw [← hα, D.first, ha]
    · rw [← hβ, D.last, hb]
  have hlen : p.length = F.m := he ▸ D.len
  have := reg.size
  have := (reg.longest max).2
  have := card_pos.mpr (show A.Nonempty from ⟨z, hzA⟩)
  have hka : F.a < k := reg.openings.a_lt
  have hkb : F.b < k := reg.openings.b_lt
  have info (u) (hu : u ∈ A) := reg.contacts hu
  rw [hα, hβ, he] at info
  refine ⟨A, k - F.a, F.m - (k - F.b), hzA, by omega, by omega, by omega, by omega,
    by omega, reg.inS, ?_, reg.tour, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [← he]
    exact (D.mem_remainder.mp (reg.sub hw)).2
  · exact fun u hu => (info u hu).1.trans ha
  · exact fun u hu => (info u hu).2.1.trans hb
  · exact fun u hu i hi => ((info u hu).2.2.1 i hi).mpr
  · exact fun u hu i hi => ((info u hu).2.2.2.1 i hi).mpr

/-- Every exterior vertex has both old maxima and sends to the last vertex. -/
theorem Setting.outside (h : Setting G S α β a b d) (e : Extremal G S α β a b x y p)
    (hz : z ∈ S) (miss : z ∉ p) : α z = a ∧ β z = b ∧ G z y := by
  obtain ⟨A, l, j, hzA, c⟩ := h.cut e hz miss
  refine ⟨c.initial _ hzA, c.terminal _ hzA, ?_⟩
  have hj := c.last
  have hi : p.length - 1 < p.length := by omega
  have hl := e.path.last
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi] at hl
  rw [← Option.some.inj hl]
  exact c.right _ hzA _ hi (by omega)

theorem Cut.exchange (c : Cut G S A α β a b d l j p) (e : Extremal G S α β a b x y p)
    (t : Tour G A) : Extremal G S α β a b x y (p.take l ++ t.p ++ p.drop j) := by
  have := c.first
  have := c.middle
  have := c.last
  have hi : l - 1 < p.length := by omega
  have dis : List.Disjoint p t.p := fun _ hz h => c.dis _ (t.path.inside _ h) hz
  have hp := spliced_path e.path (t.path.mono c.sub) dis hi c.last
    (c.left _ t.path.start_in _ hi (by omega)) (c.right _ t.path.end_in _ c.last le_rfl) (by omega)
  rw [show l - 1 + 1 = l by omega] at hp
  refine ⟨hp, e.start, e.finish, ?_⟩
  intro u v r hr hu hv
  have := e.best hr hu hv
  rw [List.length_append, List.length_append, List.length_take_of_le (by omega),
    List.length_drop, t.len, c.size]
  omega

/-- The removed middle now lies outside an equally long path. -/
theorem Cut.off_middle (c : Cut G S A α β a b d l j p) (h : Setting G S α β a b d)
    (e : Extremal G S α β a b x y p) (hi : i < p.length) (hl : l ≤ i) (hj : i < j) :
    β p[i] = b ∧ G p[i] y := by
  obtain ⟨t⟩ := c.tour
  have hp := e.path
  have hm := List.getElem_mem hi
  refine (h.outside (c.exchange e t) (hp.inside _ hm) ?_).2
  intro hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (hpre | ht) | hsuf
  · obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hpre
    rw [List.getElem_take] at he
    have := hp.nodup.getElem_inj_iff.mp he
    rw [List.length_take] at hk
    omega
  · exact c.dis _ (t.path.inside _ ht) hm
  · obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hsuf
    rw [List.getElem_drop] at he
    have := hp.nodup.getElem_inj_iff.mp he
    omega

/-- The last vertex needs a child in the contact prefix. -/
theorem Cut.child (c : Cut G S A α β a b d l j p) (h : Setting G S α β a b d)
    (e : Extremal G S α β a b x y p) :
    ∃ i, ∃ hi : i < p.length, i < l ∧ G y p[i] := by
  classical
  by_contra hn
  have sub : outNeighbors G S y ⊆ (p.drop j).toFinset := by
    intro w hw
    obtain ⟨hw, edge⟩ := mem_outNeighbors.mp hw
    have hm : w ∈ p := by
      by_contra miss
      exact h.orient edge (h.outside e hw miss).2.2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hl : l ≤ i := by
      by_contra h'
      exact hn ⟨i, hi, by omega, edge⟩
    have hj : j ≤ i := by
      by_contra h'
      exact h.orient edge (c.off_middle h e hi hl (by omega)).2
    refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨i - j,
      by rw [List.length_drop]; omega, ?_⟩)
    rw [List.getElem_drop]
    exact e.path.nodup.getElem_inj_iff.mpr (by omega)
  have hy : y ∈ (p.drop j).toFinset := List.mem_toFinset.mpr (suffix_path e.path c.last).end_mem
  have hlt : outNeighbors G S y ⊂ (p.drop j).toFinset :=
    ⟨sub, fun hs => h.orient (mem_outNeighbors.mp (hs hy)).2 (mem_outNeighbors.mp (hs hy)).2⟩
  have := card_lt_card hlt
  rw [List.toFinset_card_of_nodup (e.path.nodup.sublist (List.drop_sublist _ _)),
    List.length_drop] at this
  have := h.full y e.path.end_in
  have := e.finish
  have := c.tail
  omega

/-- Split the prefix before the child. After the first part take the
opening, the suffix, the rest of the prefix and the old middle. -/
theorem Cut.impossible (c : Cut G S A α β a b d l j p) (h : Setting G S α β a b d)
    (e : Extremal G S α β a b x y p) : False := by
  obtain ⟨i, hi, hil, edge⟩ := c.child h e
  obtain ⟨t⟩ := c.tour
  have := c.middle
  have := c.last
  have := c.first
  have hp := e.path
  have dis : List.Disjoint p t.p := fun _ hz h => c.dis _ (t.path.inside _ h) hz
  have endV := (t.path.mono c.sub).append (suffix_path hp c.last)
    (c.right _ t.path.end_in _ c.last le_rfl) (fun _ hw hz => dis (List.drop_subset _ _ hz) hw)
  have hj : j - 1 < p.length := by omega
  have rest := between_path hp hj (j := i) (by omega)
  rw [show j - 1 + 1 = j by omega] at rest
  have dis1 : List.Disjoint t.p ((p.take j).drop i) :=
    fun _ hw hz => dis (List.take_subset _ _ (List.drop_subset _ _ hz)) hw
  have dis2 : List.Disjoint (p.drop j) ((p.take j).drop i) :=
    fun _ hw hz => prefix_suffix_disjoint hp.nodup le_rfl (List.drop_subset _ _ hz) hw
  have tail := endV.append rest edge (List.disjoint_append_left.mpr ⟨dis1, dis2⟩)
  have hb := (c.off_middle h e hj (by omega) (by omega)).1
  have := t.path.positive
  by_cases hi0 : i = 0
  · have := e.best tail (c.initial _ t.path.start_in) hb
    rw [List.length_append, List.length_append, List.length_drop, List.length_drop,
      List.length_take_of_le c.last.le] at this
    omega
  · have hi' : i - 1 < p.length := by omega
    have pre := prefix_path hp hi'
    rw [show i - 1 + 1 = i by omega] at pre
    have dis3 : List.Disjoint (p.take i) ((p.take j).drop i) := by
      have hh := prefix_suffix_disjoint (p := p.take j)
        (hp.nodup.sublist (List.take_sublist _ _)) (i := i) le_rfl
      rwa [List.take_take, Nat.min_eq_left (by omega)] at hh
    have new := pre.append tail (c.left _ t.path.start_in _ hi' (by omega))
      (List.disjoint_append_right.mpr ⟨List.disjoint_append_right.mpr
        ⟨fun _ hw => dis (List.take_subset _ _ hw), prefix_suffix_disjoint hp.nodup (by omega)⟩,
       dis3⟩)
    have := e.best new e.start hb
    rw [List.length_append, List.length_append, List.length_append,
      List.length_take_of_le hi.le, List.length_drop, List.length_drop,
      List.length_take_of_le c.last.le] at this
    omega

/-- No minimum can belong to the first class. -/
theorem First.impossible (hf : First G S α β d) (hm : Minimum G d S.card)
    (H : Charged G S α β d) (ho : Oriented G) (hd : 0 < d) : False := by
  classical
  have hs := hf.strong hm ho hd H
  obtain ⟨full, z, hz, hn⟩ := hf
  have hne : S.Nonempty := ⟨z, hz⟩
  obtain ⟨x, hx, hi⟩ := exists_max_image S α hne
  obtain ⟨y, hy, hout⟩ := exists_max_image S β hne
  obtain ⟨x', r, hα, hr⟩ := H.starts z hz
  obtain ⟨y', s, hβ, hs'⟩ := H.stops z hz
  have ha := hα.trans_le (hi x' hr.start_in)
  have hb := hβ.trans_le (hout y' hs'.end_in)
  have setting : Setting G S α β (α x) (β y) d :=
    ⟨ho, hs, hd, ha, hb, hi, hout, H, full, hm⟩
  obtain ⟨q, hq⟩ := hs x hx y hy
  let W := fun p => ∃ u v, Path G S u v p ∧ α u = α x ∧ β v = β y
  have hw : W q := ⟨x, y, hq, rfl, rfl⟩
  obtain ⟨p, ⟨u, v, hp, hu, hv⟩, best⟩ := longest_of_bounded W List.length S.card
    ⟨_, hw⟩ (by rintro _ ⟨_, _, h, _⟩; exact h.card_bound)
  have e : Extremal G S α β (α x) (β y) u v p :=
    ⟨hp, hu, hv, fun _ _ _ h hu hv => best _ ⟨_, _, h, hu, hv⟩⟩
  by_cases hall : S ⊆ p.toFinset
  · have := card_le_card hall
    rw [List.toFinset_card_of_nodup hp.nodup] at this
    have := H.test hp (by omega) (by omega)
    obtain ⟨k, reg⟩ := saturated ho hne ha (b := β y) (by omega) H.indegree full hi hout
    exact hn ⟨S, k, hz, Subset.rfl, fun _ _ _ h _ => h, fun _ _ _ h _ => h, reg⟩
  · have hmiss : ∃ w ∈ S, w ∉ p := by
      by_contra hn'
      exact hall (fun w hw => List.mem_toFinset.mpr (by
        by_contra h
        exact hn' ⟨w, hw, h⟩))
    obtain ⟨w, hw, miss⟩ := hmiss
    obtain ⟨A, l, j, _, cut⟩ := setting.cut e hw miss
    exact cut.impossible setting e

/-- Proposition 6, with the new graph realized on a finite set
of the same ambient vertex type. -/
theorem target_of_no_long_cycle (ho : Oriented G) (hs : Strong G S) (hne : S.Nonempty)
    (hd : 0 < d) (hi : ∀ x ∈ S, d ≤ (inNeighbors G S x).card)
    (hout : ∀ x ∈ S, d ≤ (outNeighbors G S x).card)
    (hc : ∀ ⦃p⦄, Cycle G S p → p.length ≤ 2*d) :
    ∃ W v α a, Target G W v α d a := by
  classical
  obtain ⟨T, α, β, init⟩ := initial_candidate ho hs hne hd hi hout hc
  obtain ⟨W, α', β', ⟨H, hf | ⟨v, B⟩⟩, hm⟩ := minimum_exists init
  · exact False.elim (hf.impossible hm H ho hd)
  · obtain ⟨a, h⟩ := B.target H hm ho hd
    exact ⟨W, v, α', a, h⟩

end Jackson.Circle
