import Jackson.RootedDelete

/-!
# Children of the root

A child of low degree that minimizes the degree among the children, or
a child with no child in that set, would permit deletion. If it sends to
x, use the other parent of x to construct a source to which the boundary
comparison applies. The equality case at degree four rules out the sole
remaining loss there.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S J : Finset V}
variable {r x a u v : V} {p q : List V} {n C D : ℕ}

theorem Base.parents (h : Base G S r x D)
    (ha : a ∈ S) (hu : u ∈ S) (hne : a ≠ u) (ea : G a x) (eu : G u x) :
    inNeighbors G S x = {a, u} := by
  have sub : ({a, u} : Finset V) ⊆ inNeighbors G S x := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact mem_inNeighbors.mpr ⟨ha, ea⟩
    have he := Finset.mem_singleton.mp hb
    subst b
    exact mem_inNeighbors.mpr ⟨hu, eu⟩
  exact (Finset.eq_of_subset_of_card_le sub (by rw [h.two, Finset.card_pair hne])).symm

theorem Minimum.five (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (hu : u ∈ S) (hax : a ≠ x) (hux : u ≠ x) (hur : u ≠ r)
    (eau : G a u) (ea : G a x) (eu : G u x) (ex : G x u) :
    5 ≤ (inNeighbors G S u).card := by
  have hfour := ((h.opposite u hu x h.parent eu ex).resolve_left (fun h => hux h.1)).2
  by_contra hn
  obtain ⟨t, ht, htu, eut, et, _⟩ := h.four_return hC hu hur (by omega)
  have hau : a ≠ u := fun e => h.noLoop u hu (e ▸ eau)
  have hmem := mem_inNeighbors.mpr ⟨ht, et⟩
  rw [h.toBase.parents ha hu hau ea eu] at hmem
  have hta := (Finset.mem_insert.mp hmem).resolve_right (fun h => htu (Finset.mem_singleton.mp h))
  subst t
  exact (h.opposite a ha u hu eau eut).elim (fun h => hax h.1) (fun h => hux h.1)

theorem Minimum.common_child (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (har : a ≠ r) (hax : a ≠ x) (ea : G a x)
    (safe : SafeLoss G S r a D)
    (sub : J ⊆ S) (hr : r ∉ J) (hx : x ∉ J) (haj : a ∉ J)
    (hu : u ∈ J) (leave : Path G ((S.erase r).erase a) u x (u :: q))
    (off : ∀ b ∈ q, b ∉ J) (hv : v ∈ J) (hcount : 2 ≤ (inNeighbors G {r, a} v).card) :
    (∀ p, Path G J v u p → p.length + 3 ≤ (inNeighbors G S v).card) ∧
    (v = u → G x u → 5 ≤ (inNeighbors G S u).card) := by
  have hsub : inNeighbors G {r, a} v ⊆ {r, a} := fun _ h => (mem_inNeighbors.mp h).1
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair har.symm]
    exact hcount)
  have erv : G r v := (mem_inNeighbors.mp (show r ∈ inNeighbors G {r, a} v
    by rw [heq]; simp)).2
  have eav : G a v := (mem_inNeighbors.mp (show a ∈ inNeighbors G {r, a} v
    by rw [heq]; simp)).2
  obtain ⟨hda, had⟩ := safe v (sub hv) eav (fun _ => erv)
  have hux : u ≠ x := fun e => hx (e ▸ hu)
  have hlen : 1 ≤ q.length := by
    have := leave.two_vertices hux
    rw [List.length_cons] at this
    omega
  have bound : ∀ p, Path G J v u p → p.length + q.length + 2 ≤ (inNeighbors G S v).card := by
    intro p hp
    have hd : List.Disjoint p q := fun b hb hm => off b hm (hp.inside b hb)
    have leave' := leave.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have hpath := (hp.mono sub).continueTo leave' hd
    have hm : a ∉ p ++ q := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact haj (hp.inside _ hm)
      exact (Finset.mem_erase.mp (leave.inside a (.tail _ hm))).1 rfl
    have hn : r ∉ a :: (p ++ q) := by
      intro hn
      rcases List.mem_cons.mp hn with he | hn
      · exact har he.symm
      rcases List.mem_append.mp hn with hn | hn
      · exact hr (hp.inside _ hn)
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (leave.inside r (.tail _ hn))).2).1 rfl
    have hf := h.floor har ((hpath.cons ha eav hm).snoc h.root h.edge hn)
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    omega
  constructor
  · intro p hp
    have := bound p hp
    omega
  intro he ex
  subst v
  by_cases eu : G u x
  · exact h.five hC ha (sub hu) hax hux (fun e => hr (e ▸ hu)) eav ea eu ex
  obtain ⟨w, l, he, hl, ew, _⟩ := leave.uncons hux
  have hlen' := hl.two_vertices (fun e => eu (e ▸ ew))
  have hq := (List.cons.inj he).2
  have hb := bound _ (Path.singleton hu)
  rw [hq, List.length_singleton] at hb
  omega

theorem Minimum.no_safe_child (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (era : G r a) (safe : SafeLoss G S r a D) : False := by
  have har : a ≠ r := fun e => h.noLoop r h.root (e ▸ era)
  have hax : a ≠ x := fun e => h.noBack (e ▸ era)
  by_cases ea : G a x
  case neg => exact h.delete_misses hC ha har hax ea safe
  obtain ⟨t, ht, hta⟩ := Finset.exists_mem_ne (show 1 < (inNeighbors G S x).card
    by rw [h.two]; decide) a
  obtain ⟨hts, et⟩ := mem_inNeighbors.mp ht
  have htx : t ≠ x := fun e => h.noLoop x h.parent (e ▸ et)
  have htr : t ≠ r := fun e => h.noBack (e ▸ et)
  let F := (S.erase r).erase a
  have htF : t ∈ F.erase x := Finset.mem_erase.mpr
    ⟨htx, Finset.mem_erase.mpr ⟨hta, Finset.mem_erase.mpr ⟨htr, hts⟩⟩⟩
  obtain ⟨J, ⟨v, hv⟩, hj, hs, closed, reach⟩ := exists_source_to G htF
  have hJF : J ⊆ F := hj.trans (Finset.erase_subset _ _)
  have hJr : J ⊆ S.erase r := hJF.trans (Finset.erase_subset _ _)
  have hjs : J ⊆ S := hJr.trans (Finset.erase_subset _ _)
  have hnj : r ∉ J := fun hm => (Finset.mem_erase.mp (hJr hm)).1 rfl
  have haj : a ∉ J := fun hm => (Finset.mem_erase.mp (hJF hm)).1 rfl
  have hxj : x ∉ J := fun hm => (Finset.mem_erase.mp (hj hm)).1 rfl
  have hxf : x ∈ F := Finset.mem_erase.mpr
    ⟨hax.symm, Finset.mem_erase.mpr ⟨h.distinct, h.parent⟩⟩
  obtain ⟨p, hp⟩ := reach v hv
  have hnx : x ∉ p := fun hm => (Finset.mem_erase.mp (hp.inside x hm)).1 rfl
  obtain ⟨u, hu, q, hq, off⟩ :=
    ((hp.mono (Finset.erase_subset _ _)).snoc hxf et hnx).depart hv
  have hra := (Path.singleton h.root).snoc ha era (by simp [har])
  have sb : SmallBoundary G S J {r, a} r x u := by
    have hno : r ∉ u :: q := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hq.inside r hm)).2).1 rfl
    refine ⟨hjs, hnj, hxj, hs, hu, ⟨q, hq.mono ((Finset.erase_subset _ _).trans
      (Finset.erase_subset _ _)), hno, off⟩, Finset.card_le_two, ?_, ?_, ?_⟩
    · intro b hb w hw e
      by_cases hbx : b = x
      · exact .inr (.inl hbx)
      by_cases hbA : b ∈ ({r, a} : Finset V)
      · exact .inr (.inr hbA)
      have hbr : b ≠ r := fun e => hbA (by simp [e])
      have hba : b ≠ a := fun e => hbA (by simp [e])
      exact .inl (closed b (Finset.mem_erase.mpr ⟨hbx, Finset.mem_erase.mpr
        ⟨hba, Finset.mem_erase.mpr ⟨hbr, hb⟩⟩⟩) w hw e)
    · intro b hb _
      rcases Finset.mem_insert.mp hb with he | hb
      · subst b
        exact ⟨_, Path.singleton h.root, by simpa using hnj⟩
      have he := Finset.mem_singleton.mp hb
      subst b
      exact ⟨_, hra, by simp [hnj, haj]⟩
    exact fun w hw => h.common_child hC ha har hax ea safe hjs hnj hxj haj hu hq off hw
  have hrx := hra.snoc h.parent ea (by simp [h.distinct, hax.symm])
  obtain ⟨w, hw, hwj⟩ := sb.intercepts h hC hrx
  simp only [List.mem_append, List.mem_singleton] at hw
  rcases hw with (he | he) | he
  · exact hnj (he ▸ hwj)
  · exact haj (he ▸ hwj)
  · exact hxj (he ▸ hwj)

/-- Every child of the root has full degree and sends to another child. -/
theorem Minimum.children (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (era : G r a) :
    (inNeighbors G S a).card = D ∧ ∃ b ∈ S, G r b ∧ G a b := by
  have har : a ≠ r := fun he => h.noLoop r h.root (he ▸ era)
  obtain ⟨p, _, he⟩ := h.exact_degree hC ha har
  constructor
  · by_contra hn
    have hlow : (inNeighbors G S a).card < D := by omega
    let R := outNeighbors G S r
    have haR : a ∈ R := mem_outNeighbors.mpr ⟨ha, era⟩
    obtain ⟨b, hb, hmin⟩ := R.exists_min_image (fun b => (inNeighbors G S b).card) ⟨a, haR⟩
    obtain ⟨hbs, erb⟩ := mem_outNeighbors.mp hb
    apply h.no_safe_child hC hbs erb
    intro v hv _ hrv
    exact ⟨lt_of_le_of_lt (hmin a haR) hlow,
      hmin v (mem_outNeighbors.mpr ⟨hv, hrv erb⟩)⟩
  · by_contra hn
    apply h.no_safe_child hC ha era
    intro v hv e hrv
    exact False.elim (hn ⟨v, hv, hrv era, e⟩)

end Jackson.Rooted
