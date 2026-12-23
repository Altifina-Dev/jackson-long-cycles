import Jackson.RootedEntry

/-!
# Initial deletion at a vertex of least degree in B

The prefix through the last lost parent is at least as long as the
number of lost parents. Appending a surviving path to the exit and then
continuing to the root bounds this prefix and the surviving path together.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B H : Finset V}
variable {r x y z q e w v : V} {D n C : ℕ} {W : List V}

theorem last_prefix (hp : Path G B e w W) (hit : ∃ a ∈ W, G a v) :
    ∃ a l, Path G B e a l ∧ G a v ∧ (∀ b ∈ l, b ∈ W) ∧
      (inNeighbors G W.toFinset v).card ≤ l.length := by
  obtain ⟨i, a, t, rfl, ea, tail⟩ := last_contact (fun a => G a v) hit
  refine ⟨a, _, hp.through, ea, ?_, ?_⟩
  · intro b hb
    rw [show i ++ a :: t = (i ++ [a]) ++ t by simp]
    exact List.mem_append_left _ hb
  have sub : inNeighbors G (i ++ a :: t).toFinset v ⊆ (i ++ [a]).toFinset := by
    intro b hb
    obtain ⟨hb, eb⟩ := mem_inNeighbors.mp hb
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp (List.mem_toFinset.mp hb) with hm | hm
    · exact List.mem_append_left _ hm
    have he := (List.mem_cons.mp hm).resolve_right (fun h => tail b h eb)
    exact List.mem_append_right _ (List.mem_singleton.mpr he)
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

structure Least (G : V → V → Prop) (S B : Finset V) (r x y z e : V) (D n C : ℕ) : Prop
    extends Block G S B r x y z D n C where
  start : e ∈ B
  minimum : ∀ a ∈ B, (inNeighbors G S e).card ≤ (inNeighbors G S a).card
  small : (inNeighbors G S e).card + 17 ≤ D

theorem Block.least_in (h : Block G S B r x y z D n C) :
    ∃ e, Least G S B r x y z e D n C := by
  obtain ⟨e, he, hmin⟩ := B.exists_min_image (fun b => (inNeighbors G S b).card) h.nonempty
  refine ⟨e, h, he, hmin, ?_⟩
  obtain ⟨a, ha, hlow⟩ := h.toCounter.internal h.error h.search h.nonempty h.inS h.noX
  have := hmin a ha
  have := h.degree ha
  have := allowance_le G r a 1
  have := pair_bound G y x a
  have := h.toCounter.large h.error
  omega

theorem Least.cap (h : Least G S B r x y z e D n C) (hp : Path G S e r W) :
    W.length ≤ (inNeighbors G S e).card := by
  have := h.floor (mem_field.mp (h.sub h.start)).2.1 hp
  have := h.small
  omega

noncomputable def leftOver (G : V → V → Prop) (B : Finset V) (W : List V) (q : V) :=
  ancestors G (B \ W.toFinset) q

theorem left_sub : leftOver G B W q ⊆ B \ W.toFinset :=
  fun _ h => (mem_ancestors.mp h).1

theorem left_reach (hv : v ∈ leftOver G B W q) :
    ∃ p, Path G (leftOver G B W q) v q p := by
  obtain ⟨_, p, hp⟩ := mem_ancestors.mp hv
  exact ⟨p, hp.in_ancestors⟩

theorem Least.prefix_bound (h : Least G S B r x y z e D n C)
    (hp : Path G B e w W) (send : Sends G S B r x q)
    (hit : ∃ a ∈ W, G a v) {p : List V} (hr : Path G (leftOver G B W q) v q p) :
    (inNeighbors G W.toFinset v).card + p.length + 3 ≤ (inNeighbors G S e).card := by
  obtain ⟨a, l, hl, ea, hin, hle⟩ := last_prefix hp hit
  have hd : List.Disjoint l p := fun i hi hm =>
    (Finset.mem_sdiff.mp (left_sub (hr.inside i hm))).2 (List.mem_toFinset.mpr (hin i hi))
  have sub : leftOver G B W q ⊆ B := left_sub.trans Finset.sdiff_subset
  obtain ⟨m, hm, hlen⟩ := h.toBlock.return_path (hl.append (hr.mono sub) ea hd) send
  have := h.cap hm
  rw [List.length_append] at hlen
  omega

theorem Least.allowed_after (h : Least G S B r x y z e D n C)
    (hp : Path G B e w W) (hq : q ∈ B) (send : Sends G S B r x q) (hno : q ∉ W) :
    Allowed G (leftOver G B W q) r x y q D := by
  let H := leftOver G B W q
  have sub : H ⊆ B := left_sub.trans Finset.sdiff_subset
  have hqh : q ∈ H := self_mem_ancestors G (Finset.mem_sdiff.mpr
    ⟨hq, fun h => hno (List.mem_toFinset.mp h)⟩)
  refine ⟨hqh, fun hm => h.noy (sub hm), fun _ h => left_reach h, ?_⟩
  intro v hv p hr
  have inc : inNeighbors G B v ⊆ inNeighbors G H v ∪ inNeighbors G W.toFinset v := by
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    by_cases hw : a ∈ W.toFinset
    · exact Finset.mem_union_right _ (mem_inNeighbors.mpr ⟨hw, e⟩)
    have h' := parent_mem_ancestors (Finset.mem_sdiff.mpr ⟨ha, hw⟩) hv e
    exact Finset.mem_union_left _ (mem_inNeighbors.mpr ⟨h', e⟩)
  have hcnt := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  unfold H at hcnt
  by_cases hit : ∃ a ∈ W, G a v
  · have hb := h.prefix_bound hp send hit hr
    have hd := h.toBlock.degree (sub hv)
    have hs := h.small
    by_cases er : G r v
    · have hfull := (h.toMinimum.children h.error (h.toBlock.inS (sub hv)) er).1
      have := allowance_le G r v 1
      omega
    have := h.minimum v (sub hv)
    simp only [allowance, er, ite_false] at hd
    omega
  have hem : inNeighbors G W.toFinset v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb, e⟩ := mem_inNeighbors.mp hb
    exact hit ⟨b, List.mem_toFinset.mp hb, e⟩
  rw [hem, Finset.card_empty] at hcnt
  have := (h.toBlock.allowed hq send).floor v (sub hv) p (hr.mono sub)
  omega

theorem Least.exits_if_cover (h : Least G S B r x y z e D n C)
    {c : List V} (hc : Cycle G (outNeighbors G S r) c) (len : 3 ≤ c.length)
    (hp : Path G B e w W) (cover : ∀ a ∈ c, a ∈ W)
    (hq : q ∈ B) (send : Sends G S B r x q) : q ∈ W := by
  by_contra hn
  let H := leftOver G B W q
  have allow := h.allowed_after hp hq send hn
  have sub : H ⊆ B := left_sub.trans Finset.sdiff_subset
  have miss : ∀ a ∈ c, a ∉ H := fun a ha hm =>
    (Finset.mem_sdiff.mp (left_sub hm)).2 (List.mem_toFinset.mpr (cover a ha))
  have hc' := hc.restrict (T := B) (fun a ha => hp.inside a (cover a ha))
  obtain ⟨a, _, hpath, _⟩ := hc
  obtain ⟨l, hl⟩ := h.strongB a (hp.inside a (cover a hpath.start_mem)) q hq
  obtain ⟨t, k, hk⟩ := hl.enter allow.target
  obtain ⟨b, hb, m, hm, _, hlong, _, hin⟩ := hc'.before hk.toPath hpath.start_mem
  have ht := hk.target
  have htc : t ∉ c := fun hc => miss t hc ht
  have hlen := hlong htc
  have he : Entrance G B H b t m := by
    refine ⟨hm, ht, ?_⟩
    intro a ha h
    exact hk.only a ((hin a ha).resolve_left (fun hm => miss _ hm h)) h
  have hnr : r ∉ m := fun ha => h.toBlock.noR (hm.inside _ ha)
  have hsb : B ⊆ insert r B := fun _ h => Finset.mem_insert_of_mem h
  have erb := (mem_outNeighbors.mp (hpath.inside b hb)).2
  have enter : Entrance G (insert r B) H r t (r :: m) := by
    refine ⟨(hm.mono hsb).cons (Finset.mem_insert_self _ _) erb hnr, ht, ?_⟩
    intro a ha h'
    exact he.only a ((List.mem_cons.mp ha).resolve_left
      (fun he => h.toBlock.noR (he ▸ sub h'))) h'
  have hit : ∃ a ∈ W, G a t := by
    obtain ⟨d, i, rfl, hi, ed, hno⟩ := hm.unsnoc (fun e => htc (e ▸ hb))
    by_cases hd : d ∈ W
    · exact ⟨d, hd, ed⟩
    have hdh : d ∈ H := parent_mem_ancestors
      (Finset.mem_sdiff.mpr ⟨hi.end_in, fun h => hd (List.mem_toFinset.mp h)⟩) ht ed
    have hdt := he.only d (List.mem_append_left _ hi.end_mem) hdh
    exact False.elim (hno (hdt ▸ hi.end_mem))
  have hstart : orderTo G H t q + 3 ≤ D := by
    obtain ⟨l, hl, he, _⟩ := order_spec (left_reach ht)
    have bound := h.prefix_bound hp send hit hl
    have := h.small
    change orderTo G (leftOver G B W q) t q + 3 ≤ D
    omega
  obtain ⟨v, hv, hno, ev⟩ := send
  exact h.toBlock.no_entrance sub allow (δ := 1) le_rfl hstart (by simp) enter
    (by rw [List.length_cons]; omega) hv hno ev (by simp)

theorem Least.through_two (h : Least G S B r x y z e D n C)
    {a b : V} (edge : G a b) :
    ∃ w W, Path G B e w W ∧ (a ∈ B → a ∈ W) ∧ (b ∈ B → b ∈ W) := by
  by_cases ha : a ∈ B
  · obtain ⟨l, hl⟩ := h.strongB e h.start a ha
    by_cases hb : b ∈ B
    · by_cases hm : b ∈ l
      · exact ⟨a, l, hl, fun _ => hl.end_mem, fun _ => hm⟩
      exact ⟨b, _, hl.snoc hb edge hm, fun _ => List.mem_append_left _ hl.end_mem,
        fun _ => List.mem_append_right _ (by simp)⟩
    exact ⟨a, l, hl, fun _ => hl.end_mem, fun h => False.elim (hb h)⟩
  by_cases hb : b ∈ B
  · obtain ⟨l, hl⟩ := h.strongB e h.start b hb
    exact ⟨b, l, hl, fun h => False.elim (ha h), fun _ => hl.end_mem⟩
  exact ⟨e, _, Path.singleton h.start, fun h => False.elim (ha h), fun h => False.elim (hb h)⟩

/-- First conclusion of Lemma rt:entry. Use the whole cycle if possible.
Otherwise retain its two positions before y whenever they belong to B. -/
theorem Least.all_exits (h : Least G S B r x y z e D n C) :
    ∃ w W, Path G B e w W ∧ ∀ q ∈ B, Sends G S B r x q → q ∈ W := by
  obtain ⟨c, hc, len⟩ := h.cycle
  by_cases hy : y ∈ c
  case neg =>
    have inside := h.toBlock.cycle_inside hc len hy
    have hcb := hc.restrict inside
    have hcyc := hc
    obtain ⟨a, _, hp, _⟩ := hc
    obtain ⟨l, hl⟩ := h.strongB e h.start a (inside a hp.start_mem)
    obtain ⟨w, _, m, hm, _, _, cover, _⟩ :=
      hcb.reverse.before hl.reverse (List.mem_reverse.mpr hp.start_mem)
    have hw : Path G B e w m.reverse := hm.reverse
    have hcover : ∀ a ∈ c, a ∈ m.reverse := fun b hb =>
      List.mem_reverse.mpr (cover b (List.mem_reverse.mpr hb))
    exact ⟨w, _, hw, fun _ hq => h.exits_if_cover hcyc len hw hcover hq⟩
  obtain ⟨v, l, hl, he, _⟩ := hc.reverse.spanAt (List.mem_reverse.mpr hy)
  rw [List.length_reverse] at he
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hl.first
  cases t with
  | nil => simp at he; omega
  | cons b t =>
    cases t with
    | nil => simp at he; omega
    | cons a t =>
      have htri : Path (flip G) (outNeighbors G S r) y a [y, b, a] :=
        Path.through (t := [y, b]) (p := t) hl
      have route : Path G (fieldSet S r x) a y [a, b, y] :=
        htri.reverse.mono h.toProfile.children_sub
      have edge := (List.isChain_cons_cons.mp route.chain).1
      obtain ⟨w, W, hp, ha, hb⟩ := h.through_two edge
      refine ⟨w, W, hp, ?_⟩
      intro q hq send
      by_contra hn
      have allow := h.allowed_after hp hq send hn
      have sub : leftOver G B W q ⊆ fieldSet S r x :=
        (left_sub.trans Finset.sdiff_subset).trans h.sub
      refine h.toProfile.no_y_route sub allow route (mem_outNeighbors.mp htri.end_in).2
        (by simp) ?_
      intro i hi hm
      obtain ⟨hib, hin⟩ := Finset.mem_sdiff.mp (left_sub hm)
      simp at hi
      rcases hi with rfl | rfl | rfl
      · exact hin (List.mem_toFinset.mpr (ha hib))
      · exact hin (List.mem_toFinset.mpr (hb hib))
      exact h.noy hib

end Jackson.Rooted
