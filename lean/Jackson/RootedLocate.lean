import Jackson.RootedBlock

/-!
# Locating the source using a cycle of root children

An opening of a cycle uses its entire support. Given a path leaving a
cycle, open the cycle to end at its last departure. The resulting path
retains the support of the cycle and all later vertices of the path.
-/

namespace Jackson

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B H : Finset V}
variable {r x y z q v a u : V} {D n C : ℕ} {p c : List V}

theorem Cycle.spanAt (hc : Cycle G S c) (hu : u ∈ c) :
    ∃ b l, Path G S u b l ∧ c.length = l.length ∧ ∀ w, w ∈ c ↔ w ∈ l := by
  have hc' := hc.restrict (T := c.toFinset) (fun _ hm => List.mem_toFinset.mpr hm)
  obtain ⟨b, l, hl, he⟩ := hc'.openAt hu
  obtain ⟨_, _, hp, _⟩ := hc
  have hs : c.toFinset ⊆ S := fun w hm => hp.inside w (List.mem_toFinset.mp hm)
  have sub : l.toFinset ⊆ c.toFinset := fun w h => hl.inside w (List.mem_toFinset.mp h)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup hl.nodup, List.toFinset_card_of_nodup hp.nodup, he])
  refine ⟨b, l, hl.mono hs, he, fun w => ?_⟩
  rw [← List.mem_toFinset, ← List.mem_toFinset (l := l), eq]

theorem Cycle.before (hc : Cycle G S c) (hp : Path G S u v p) (hu : u ∈ c) :
    ∃ a ∈ c, ∃ l, Path G S a v l ∧ c.length ≤ l.length ∧
      (v ∉ c → c.length + 1 ≤ l.length) ∧ (∀ w ∈ c, w ∈ l) ∧
      (∀ w ∈ l, w ∈ c ∨ w ∈ p) := by
  obtain ⟨i, w, t, rfl, hw, ht⟩ := last_contact (fun w => w ∈ c) ⟨u, hp.start_mem, hu⟩
  obtain ⟨a, l, hl, he, same⟩ := hc.reverse.spanAt (List.mem_reverse.mpr hw)
  have hsame : ∀ b, b ∈ c ↔ b ∈ l.reverse := fun b => by simpa using same b
  have hd : List.Disjoint l.reverse t := fun b hb hm => ht b hm ((hsame b).mpr hb)
  have hl' : Path G S a w l.reverse := hl.reverse
  have ha := (hsame a).mpr hl'.start_mem
  refine ⟨a, ha, _, hl'.continueTo hp.suffix hd, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse] at he ⊢
    omega
  · intro hn
    have hne : w ≠ v := fun e => hn (e ▸ hw)
    have hlen := hp.suffix.two_vertices hne
    simp only [List.length_cons, List.length_append, List.length_reverse] at he hlen ⊢
    omega
  · exact fun b hb => List.mem_append_left _ ((hsame b).mp hb)
  intro b hb
  exact (List.mem_append.mp hb).imp (hsame b).mpr (fun hm => List.mem_append_right _ (.tail _ hm))

namespace Rooted

theorem Profile.children_sub (h : Profile G S r x y z D n C) :
    outNeighbors G S r ⊆ fieldSet S r x := by
  intro a ha
  obtain ⟨ha, e⟩ := mem_outNeighbors.mp ha
  exact mem_field.mpr ⟨ha, fun he => h.noLoop r h.root (he ▸ e),
    fun he => h.noBack (he ▸ e)⟩

theorem Block.hits (h : Block G S B r x y z D n C)
    (hc : Cycle G (outNeighbors G S r) c) (len : 3 ≤ c.length) :
    ∃ b ∈ c, b ∈ B := by
  by_contra hn
  have hcf := hc.restrict (T := fieldSet S r x) (by
    obtain ⟨_, _, hp, _⟩ := hc
    exact fun w hw => h.toProfile.children_sub (hp.inside w hw))
  obtain ⟨a, _, hp, _⟩ := hc
  have ha := hp.start_mem
  obtain ⟨l, hl⟩ := h.exit_path (h.toProfile.children_sub hp.start_in) (fun h => hn ⟨a, ha, h⟩)
  obtain ⟨b, hb, m, hm, hlen, _, _, sub⟩ := hcf.before (hl.mono Finset.sdiff_subset) ha
  obtain ⟨q, hq, send⟩ := h.has_exit
  refine h.toProfile.no_y_route h.sub (h.allowed hq send) hm
    (mem_outNeighbors.mp (hp.inside b hb)).2 (len.trans hlen) ?_
  intro v hv
  exact (sub v hv).elim (fun h hv => hn ⟨v, h, hv⟩)
    (fun h => (Finset.mem_sdiff.mp (hl.inside v h)).2)

theorem Block.cycle_inside (h : Block G S B r x y z D n C)
    (hc : Cycle G (outNeighbors G S r) c) (len : 3 ≤ c.length) (hy : y ∉ c) :
    ∀ a ∈ c, a ∈ B := by
  intro a ha
  by_contra hn
  obtain ⟨b, hb, hbj⟩ := h.hits hc len
  obtain ⟨_, l, hl, _, same⟩ := hc.spanAt ha
  have hsub : c.toFinset ⊆ fieldSet S r x := by
    intro v hv
    exact h.toProfile.children_sub (hl.inside v ((same _).mp (List.mem_toFinset.mp hv)))
  have hcf : Path G c.toFinset a _ l :=
    { hl with inside := fun v hv => List.mem_toFinset.mpr ((same v).mpr hv) }
  have off : ∀ w ∈ l, w ∉ B := by
    apply hcf.propagate (fun i => i ∉ B) hn
    intro i hi j _ e _ hni hj
    have he := (h.source i (hsub hi) j hj e).resolve_left hni
    exact hy (he ▸ List.mem_toFinset.mp hi)
  exact off b ((same b).mp hb) hbj

theorem Block.intersect (h : Block G S B r x y z D n C)
    (s : Block G S H r x y z D n C) : ∃ v ∈ B, v ∈ H := by
  obtain ⟨c, hc, len⟩ := h.cycle
  by_cases hy : y ∈ c
  case neg =>
    obtain ⟨w, hw, hwb⟩ := h.hits hc len
    exact ⟨w, hwb, s.cycle_inside hc len hy w hw⟩
  obtain ⟨v, l, hl, he, same⟩ := hc.spanAt hy
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hl.first
  cases t with
  | nil => simp at he; omega
  | cons a t =>
    have common : ∀ J, Block G S J r x y z D n C → a ∈ J := by
      intro J b
      by_contra hn
      obtain ⟨w, hw, hwj⟩ := b.hits hc len
      have hwt := (List.mem_cons.mp ((same w).mp hw)).resolve_left
        (fun e => b.noy (e ▸ hwj))
      have htail := Path.suffix (p := [y]) hl
      have hcf : Path G (fieldSet S r x) a v (a :: t) :=
        htail.mono h.toProfile.children_sub
      have hrest : Path G ((fieldSet S r x).erase y) a v (a :: t) :=
        { hcf with inside := fun i hi =>
            Finset.mem_erase.mpr ⟨fun e => hl.nodup.notMem (e ▸ hi), hcf.inside i hi⟩ }
      have off : ∀ i ∈ a :: t, i ∉ J := by
        apply hrest.propagate (fun i => i ∉ J) hn
        intro i hi j _ e _ hni hj
        obtain ⟨hne, hir⟩ := Finset.mem_erase.mp hi
        exact (b.source i hir j hj e).elim hni hne
      exact off w hwt hwj
    exact ⟨a, common B h, common H s⟩

theorem Block.reach_after_y (h : Block G S B r x y z D n C)
    (hv : v ∈ fieldSet S r x) (hvy : v ≠ y) :
    ∃ b ∈ B, ∃ l, Path G ((fieldSet S r x).erase y) b v l := by
  obtain ⟨J, hj, sub, strong, closed, reach⟩ :=
    exists_source_to G (Finset.mem_erase.mpr ⟨hvy, hv⟩)
  have s : Block G S J r x y z D n C := by
    refine ⟨h.toProfile, hj, sub.trans (Finset.erase_subset _ _),
      fun hm => (Finset.mem_erase.mp (sub hm)).1 rfl, strong, ?_⟩
    intro a ha b hb e
    exact or_iff_not_imp_right.mpr (fun hn => closed a (Finset.mem_erase.mpr ⟨hn, ha⟩) b hb e)
  obtain ⟨w, hw, hwj⟩ := h.intersect s
  exact ⟨w, hw, reach w hwj⟩

end Rooted
end Jackson
