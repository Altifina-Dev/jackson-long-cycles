import Jackson.RootedOutside

/-!
# The starting vertex of an exterior path

Delete at most one exterior vertex and maximize a path to the specified
terminal. All exterior parents of the start, apart from the deleted
vertex, are on the path. The second vertex is unavailable as a parent.
A second bound comes from closing a cycle before the terminal y.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B : Finset V}
variable {r x y z e t v d : V} {D n C : ℕ} {p : List V}

structure MaxReturn (G : V → V → Prop) (Y : Finset V) (d t v : V) (p : List V) : Prop where
  path : Path G (Y.erase d) t v p
  longest : ∀ a l, Path G (Y.erase d) a v l → l.length ≤ p.length

theorem max_return {Y : Finset V} (hv : v ∈ Y.erase d) :
    ∃ t p, MaxReturn G Y d t v p := by
  obtain ⟨p, ⟨t, hp⟩, hmax⟩ := longest_path (fun p => ∃ a, Path G (Y.erase d) a v p)
    Y.card ⟨_, v, Path.singleton hv⟩
    (by rintro _ ⟨_, h⟩; exact h.card_bound.trans Finset.card_erase_le)
  exact ⟨t, p, hp, fun a l hl => hmax l ⟨a, hl⟩⟩

theorem MaxReturn.parent {Y : Finset V} (m : MaxReturn G Y d t v p)
    {a : V} (ha : a ∈ inNeighbors G Y t) : a = d ∨ a ∈ p := by
  obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
  by_cases he : a = d
  · exact Or.inl he
  right
  by_contra hn
  have hlen := m.longest a _ (m.path.cons (Finset.mem_erase.mpr ⟨he, ha⟩) e hn)
  simp at hlen
  omega

theorem Block.on_path_bound (h : Block G S B r x y z D n C)
    (m : MaxReturn G (exterior S B r x) d t v p) (len : 2 ≤ p.length) :
    (inNeighbors G (exterior S B r x) t).card + 1 ≤ p.length := by
  have hp := m.path.mono (Finset.erase_subset _ _)
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  cases l with
  | nil => simp at len
  | cons a l =>
    have et := (List.isChain_cons_cons.mp hp.chain).1
    obtain ⟨hts, _, htx⟩ := mem_field.mp (exterior_sub hp.start_in)
    obtain ⟨has, _, hax⟩ := mem_field.mp (exterior_sub (hp.inside a (.tail _ (.head _))))
    have hn : ¬ G a t := fun e => (h.opposite t hts a has et e).elim
      (fun h => htx h.1) (fun h => hax h.1)
    have sub : inNeighbors G (exterior S B r x) t ⊆ insert d l.toFinset := by
      intro b hb
      have e := (mem_inNeighbors.mp hb).2
      rcases m.parent hb with hd | hm
      · exact Finset.mem_insert.mpr (.inl hd)
      rcases List.mem_cons.mp hm with he | hm
      · exact False.elim (h.noLoop t hts (he ▸ e))
      rcases List.mem_cons.mp hm with he | hm
      · exact False.elim (hn (he ▸ e))
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm)
    have hle := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have := List.toFinset_card_le l
    rw [List.length_cons, List.length_cons]
    omega

theorem Block.cycle_parent_bound (h : Block G S B r x y z D n C)
    (m : MaxReturn G (exterior S B r x) d t v p) (last : y ∈ p → y = v) :
    (inNeighbors G (exterior S B r x) t).card + 2 < D := by
  have hp := m.path.mono (Finset.erase_subset _ _)
  have hl := h.toCounter.large h.error
  by_cases hit : ∃ a ∈ p, a ≠ y ∧ G a t
  case neg =>
    have sub : inNeighbors G (exterior S B r x) t ⊆ {d, y} := by
      intro a ha
      rcases m.parent ha with he | hm
      · simp [he]
      have he : a = y := by
        by_contra hn
        exact hit ⟨a, hm, hn, (mem_inNeighbors.mp ha).2⟩
      simp [he]
    have := (Finset.card_le_card sub).trans Finset.card_le_two
    omega
  obtain ⟨l, a, q, rfl, ⟨hay, ea⟩, late⟩ := last_contact (fun a => a ≠ y ∧ G a t) hit
  have hpre : Path G (rest S B r x y) t a (l ++ [a]) := by
    refine { hp.through with inside := ?_ }
    intro w hw
    refine Finset.mem_erase.mpr ⟨?_, hp.through.inside w hw⟩
    rintro rfl
    rcases List.mem_append.mp hw with hm | hm
    · have he := last (List.mem_append_left _ hm)
      exact (List.nodup_append'.mp hp.nodup).2.2 hm (he.symm ▸ hp.suffix.end_mem)
    exact hay (List.mem_singleton.mp hm).symm
  have hcyc := h.rest_cycle (show Cycle G _ (l ++ [a]) from ⟨t, a, hpre, ea⟩)
  have sub : inNeighbors G (exterior S B r x) t ⊆ insert d (insert y (l ++ [a]).toFinset) := by
    intro b hb
    rcases m.parent hb with he | hm
    · exact Finset.mem_insert.mpr (.inl he)
    apply Finset.mem_insert_of_mem
    by_cases hby : b = y
    · exact Finset.mem_insert.mpr (.inl hby)
    rw [show l ++ a :: q = (l ++ [a]) ++ q by simp] at hm
    have hm' := (List.mem_append.mp hm).resolve_right
      (fun h => late b h ⟨hby, (mem_inNeighbors.mp hb).2⟩)
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hm')
  have hle := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have := Finset.card_insert_le y (l ++ [a]).toFinset
  have := List.toFinset_card_le (l ++ [a])
  omega

theorem Least.start_bounds (h : Least G S B r x y z e D n C)
    (m : MaxReturn G (exterior S B r x) d t v p) (last : y ∈ p → y = v)
    (ev : G v x) (len : 2 ≤ p.length) :
    (inNeighbors G S t).card < D ∧ 2 ≤ (inNeighbors G B t).card ∧
      (inNeighbors G S t).card + 2 ≤ (inNeighbors G S e).card := by
  have hp := m.path.mono (Finset.erase_subset _ _)
  have hd := exterior_count G S B r x t
  have hcnt := h.toBlock.on_path_bound m len
  have hcyc := h.toBlock.cycle_parent_bound m last
  have hal := allowance_le G r t 1
  have hs := h.small
  have hlow : (inNeighbors G S t).card < D := by
    by_cases hit : 0 < (inNeighbors G B t).card
    · have hcross := h.cross_bound hp ev hit
      omega
    omega
  obtain ⟨hts, htr, _⟩ := mem_field.mp (exterior_sub hp.start_in)
  have hn : ¬ G r t := fun e => (ne_of_lt hlow) (h.toMinimum.children h.error hts e).1
  simp only [allowance, hn, ite_false] at hd
  have hret := h.floor htr (h.toProfile.finish (hp.mono exterior_sub) ev)
  simp only [List.length_append, List.length_singleton] at hret
  have hj : 2 ≤ (inNeighbors G B t).card := by omega
  have hcross := h.cross_bound hp ev (by omega)
  exact ⟨hlow, hj, by omega⟩

theorem Least.path_z (h : Least G S B r x y z e D n C) (hz : z ∈ rest S B r x y) :
    ∃ t p, Path G (rest S B r x y) t z p ∧ (inNeighbors G S t).card < D ∧
      2 ≤ (inNeighbors G B t).card := by
  obtain ⟨t, p, m⟩ := max_return (G := G) (Y := exterior S B r x) (d := y) hz
  refine ⟨t, p, m.path, ?_⟩
  have hno : y ∉ p := fun hm => (Finset.mem_erase.mp (m.path.inside _ hm)).1 rfl
  by_cases len : 2 ≤ p.length
  · obtain ⟨hl, hj, _⟩ := h.start_bounds m (fun hm => False.elim (hno hm))
      h.toProfile.right_parent.2 len
    exact ⟨hl, hj⟩
  have he : t = z := by
    by_contra hn
    exact len (m.path.two_vertices hn)
  subst t
  have hl := h.low
  have h4 := h.four
  have hzs := (mem_field.mp (mem_rest.mp hz).2.1).1
  have hn : ¬ G r z := by
    intro e
    have := (h.toMinimum.children h.error hzs e).1
    omega
  have sub : inNeighbors G (exterior S B r x) z ⊆ {y} := by
    intro a ha
    rcases m.parent ha with he | hm
    · exact Finset.mem_singleton.mpr he
    rw [m.path.same_ends] at hm
    exact False.elim (h.noLoop z hzs (List.mem_singleton.mp hm ▸ (mem_inNeighbors.mp ha).2))
  have hle := Finset.card_le_card sub
  rw [Finset.card_singleton] at hle
  have hd := exterior_count G S B r x z
  simp only [allowance, hn, ite_false] at hd
  omega

theorem Least.path_y (h : Least G S B r x y z e D n C) (hdy : d ≠ y)
    (send : ∃ v ∈ rest S B r x y, v ≠ d ∧ G v y) :
    ∃ t ∈ rest S B r x y, ∃ p, Path G ((exterior S B r x).erase d) t y p ∧
      (inNeighbors G S t).card < D ∧ 2 ≤ (inNeighbors G B t).card ∧
      (inNeighbors G S t).card + 2 ≤ (inNeighbors G S e).card := by
  have hy := Finset.mem_erase.mpr ⟨hdy.symm, h.toBlock.y_exterior⟩
  obtain ⟨t, p, m⟩ := max_return (G := G) hy
  obtain ⟨v, hv, hvd, e⟩ := send
  have hvs := Finset.mem_erase.mpr ⟨hvd, rest_sub hv⟩
  have hvy := (mem_rest.mp hv).1
  have test := (Path.singleton hvs).snoc hy e (by simp [Ne.symm hvy])
  have len : 2 ≤ p.length := m.longest _ _ test
  have hty : t ≠ y := by
    rintro rfl
    rw [m.path.same_ends, List.length_singleton] at len
    omega
  exact ⟨t, Finset.mem_erase.mpr ⟨hty, (Finset.mem_erase.mp m.path.start_in).2⟩,
    p, m.path, h.start_bounds m (fun _ => rfl) h.toProfile.left_parent.2 len⟩

theorem Least.y_parents (h : Least G S B r x y z e D n C) :
    (inNeighbors G S y).card + 1 ≤ (inNeighbors G S e).card +
      (inNeighbors G (exterior S B r x) y).card := by
  have := exterior_count G S B r x y
  have := allowance_le G r y 1
  have := h.y_count
  omega

theorem Least.gap (h : Least G S B r x y z e D n C) :
    (inNeighbors G S z).card < (inNeighbors G S e).card := by
  by_contra hn
  have hy := h.toProfile.left_parent.1
  have := h.least y hy
  have := h.y_parents
  have hpos : 0 < (inNeighbors G (exterior S B r x) y).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  obtain ⟨hv, e⟩ := mem_inNeighbors.mp hv
  have hvr := (mem_field.mp (exterior_sub hv)).2.1
  have hvy : v ≠ y := fun he => h.noLoop y (mem_field.mp hy).1 (he ▸ e)
  have hrest : v ∈ rest S B r x y := Finset.mem_erase.mpr ⟨hvy, hv⟩
  obtain ⟨t, ht, _, _, _, _, low⟩ := h.path_y (mem_field.mp hy).2.1.symm
    ⟨v, hrest, hvr, e⟩
  have := h.least t (mem_rest.mp ht).2.1
  omega

theorem Least.z_rest (h : Least G S B r x y z e D n C) : z ∈ rest S B r x y :=
  mem_rest.mpr ⟨h.different.symm, h.toProfile.right_parent.1,
    fun hz => not_le_of_gt h.gap (h.minimum z hz)⟩

theorem Least.five_at_e (h : Least G S B r x y z e D n C) :
    5 ≤ (inNeighbors G S e).card := by
  have := h.gap
  have := h.four
  omega

end Jackson.Rooted
