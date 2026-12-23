import Jackson.RootedInitial

/-!
# Outside B

The exterior Y is F minus B, and K removes the parent y as well.
The path covering the exits bounds the cost of entering an exterior
path. Conversely a long approach to an exit bounds every cycle in K.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B : Finset V}
variable {r x y z e t v : V} {D n C : ℕ} {p : List V}

def exterior (S B : Finset V) (r x : V) := fieldSet S r x \ B
def rest (S B : Finset V) (r x y : V) := (exterior S B r x).erase y

theorem mem_exterior : t ∈ exterior S B r x ↔ t ∈ fieldSet S r x ∧ t ∉ B :=
  Finset.mem_sdiff

theorem mem_rest : t ∈ rest S B r x y ↔ t ≠ y ∧ t ∈ fieldSet S r x ∧ t ∉ B :=
  ⟨fun h => ⟨(Finset.mem_erase.mp h).1, mem_exterior.mp (Finset.mem_erase.mp h).2⟩,
   fun h => Finset.mem_erase.mpr ⟨h.1, mem_exterior.mpr h.2⟩⟩

theorem rest_sub : rest S B r x y ⊆ exterior S B r x := Finset.erase_subset _ _

theorem exterior_sub : exterior S B r x ⊆ fieldSet S r x := Finset.sdiff_subset

theorem Block.y_exterior (h : Block G S B r x y z D n C) : y ∈ exterior S B r x :=
  mem_exterior.mpr ⟨h.toProfile.left_parent.1, h.noy⟩

theorem Least.cross_bound (h : Least G S B r x y z e D n C)
    (hp : Path G (exterior S B r x) t v p) (ev : G v x)
    (hit : 0 < (inNeighbors G B t).card) :
    (inNeighbors G B t).card + p.length + 2 ≤ (inNeighbors G S e).card := by
  obtain ⟨w, W, hw, cover⟩ := h.all_exits
  have inc : inNeighbors G B t ⊆ inNeighbors G W.toFinset t := by
    intro a ha
    obtain ⟨ha, ea⟩ := mem_inNeighbors.mp ha
    obtain ⟨ht, ht'⟩ := mem_exterior.mp hp.start_in
    exact mem_inNeighbors.mpr ⟨List.mem_toFinset.mpr (cover a ha ⟨t, ht, ht', ea⟩), ea⟩
  have hcnt := Finset.card_le_card inc
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (hit.trans_le hcnt)
  obtain ⟨ha, ea⟩ := mem_inNeighbors.mp ha
  obtain ⟨b, l, hl, eb, _, hlen⟩ := last_prefix hw ⟨a, List.mem_toFinset.mp ha, ea⟩
  have hd : List.Disjoint l p := fun i hi hm =>
    (mem_exterior.mp (hp.inside i hm)).2 (hl.inside i hi)
  have hret := h.toProfile.finish ((hl.mono h.sub).append (hp.mono exterior_sub) eb hd) ev
  have hle := h.cap hret
  simp only [List.length_append, List.length_singleton] at hle
  omega

theorem Least.y_count (h : Least G S B r x y z e D n C) :
    (inNeighbors G B y).card + 3 ≤ (inNeighbors G S e).card := by
  by_cases hit : 0 < (inNeighbors G B y).card
  · exact h.cross_bound (Path.singleton h.toBlock.y_exterior) h.toProfile.left_parent.2 hit
  have := h.least _ (h.sub h.start)
  have := h.four
  omega

theorem Block.rest_cycle (h : Block G S B r x y z D n C)
    (hc : Cycle G (rest S B r x y) p) : p.length + 10 < D := by
  have hc' := hc
  obtain ⟨v, _, hpath, _⟩ := hc
  obtain ⟨hvy, hv, hno⟩ := mem_rest.mp hpath.start_in
  obtain ⟨b, hb, l, hl⟩ := h.reach_after_y hv hvy
  obtain ⟨q, hq, m, hm, off⟩ := hl.depart hb
  cases m with
  | nil =>
    have he : q = v := Option.some.inj hm.last
    exact False.elim (hno (he ▸ hq))
  | cons a t =>
    have edge := (List.isChain_cons_cons.mp hm.chain).1
    have ha := Path.suffix (p := [q]) hm
    have hr : Path G (rest S B r x y) a v (a :: t) := by
      refine { ha with inside := ?_ }
      intro i hi
      obtain ⟨hiy, hif⟩ := Finset.mem_erase.mp (ha.inside i hi)
      exact mem_rest.mpr ⟨hiy, hif, off i hi⟩
    obtain ⟨hay, haf, hno'⟩ := mem_rest.mp hr.start_in
    obtain ⟨s, hs, hlen⟩ := h.long_to_exit hq haf hno' hay edge
    obtain ⟨w, k, hk, hle⟩ := hr.through_cycle hc' hpath.start_mem
    have sub : insert r B ⊆ S := Finset.insert_subset_iff.mpr ⟨h.root, h.inS⟩
    have sk : rest S B r x y ⊆ S := fun _ h => (mem_field.mp (mem_rest.mp h).2.1).1
    have hd : List.Disjoint s k := by
      intro i hi hm
      obtain ⟨_, hif, hn⟩ := mem_rest.mp (hk.inside i hm)
      exact (Finset.mem_insert.mp (hs.inside i hi)).elim (mem_field.mp hif).2.1 hn
    have hshort := h.short ((hs.mono sub).append (hk.mono sk) edge hd)
    rw [List.length_append] at hshort
    omega

theorem exterior_count (G : V → V → Prop) (S B : Finset V) (r x t : V) :
    (inNeighbors G S t).card ≤ (inNeighbors G B t).card +
      (inNeighbors G (exterior S B r x) t).card + 1 + allowance G r t 1 := by
  let U := inNeighbors G B t ∪ inNeighbors G (exterior S B r x) t
  have cnt : (insert x U).card ≤ (inNeighbors G B t).card +
      (inNeighbors G (exterior S B r x) t).card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
  have sub : ∀ a ∈ inNeighbors G S t, a ∈ insert x U ∨ a = r := by
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    by_cases hr : a = r
    · exact .inr hr
    left
    by_cases hx : a = x
    · exact Finset.mem_insert.mpr (.inl hx)
    apply Finset.mem_insert_of_mem
    by_cases hb : a ∈ B
    · exact Finset.mem_union_left _ (mem_inNeighbors.mpr ⟨hb, e⟩)
    exact Finset.mem_union_right _ (mem_inNeighbors.mpr
      ⟨mem_exterior.mpr ⟨mem_field.mpr ⟨ha, hr, hx⟩, hb⟩, e⟩)
  unfold allowance
  split
  · have hs : inNeighbors G S t ⊆ insert r (insert x U) := fun a ha =>
      Finset.mem_insert.mpr (sub a ha).symm
    exact (Finset.card_le_card hs).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right cnt 1))
  next hn =>
    have hs : inNeighbors G S t ⊆ insert x U := fun a ha =>
      (sub a ha).resolve_right (fun he => hn (he ▸ (mem_inNeighbors.mp ha).2))
    exact (Finset.card_le_card hs).trans cnt

end Jackson.Rooted
