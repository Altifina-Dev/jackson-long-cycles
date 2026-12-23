import Jackson.RootedGreedy

/-!
# Degree accounting after a greedy deletion

The two loss bounds compare the surviving path with the two terms in
the degree floor. The remaining ancestors of q, with q itself removed,
have a nonempty source. Only q and the two earlier exterior vertices
need to be paid for at that source.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S H J : Finset V}
variable {r x y z q t v w : V} {D n C δ : ℕ} {P R : List V}

structure Allowed (G : V → V → Prop) (H : Finset V) (r x y q : V) (D : ℕ) : Prop where
  target : q ∈ H
  outside : y ∉ H
  reach : ∀ v ∈ H, ∃ p, Path G H v q p
  floor : ∀ v ∈ H, ∀ p, Path G H v q p →
    min (D - allowance G r v 1) (p.length + 3) ≤
      (inNeighbors G H v).card + (inNeighbors G {y, x} v).card

theorem pair_bound (G : V → V → Prop) (y x v : V) : (inNeighbors G {y, x} v).card ≤ 2 :=
  (Finset.card_le_card (show inNeighbors G {y, x} v ⊆ {y, x}
    from fun _ hm => (mem_inNeighbors.mp hm).1)).trans Finset.card_le_two

theorem Allowed.two (h : Allowed G H r x y q D) (hl : 60 < D) :
    2 ≤ (inNeighbors G H q).card := by
  have hf := h.floor q h.target _ (Path.singleton h.target)
  have := allowance_le G r q 1
  have := pair_bound G y x q
  rw [List.length_singleton] at hf
  omega

theorem Allowed.remaining (h : Allowed G H r x y q D)
    (greedy : Greedy G H t q P) (hl : 60 < D) (hδ : δ ≤ 1)
    (start : orderTo G H t q + 3 ≤ D)
    (child : δ = 0 → ∀ v ∈ H, G r v → orderTo G H v q + 3 ≤ D)
    (hv : v ∈ H \ P.toFinset) (hR : Path G (H \ P.toFinset) v q R) :
    min (D - allowance G r v δ) (R.length + 2) + (inNeighbors G P.toFinset v).card ≤
      (inNeighbors G H v).card + (inNeighbors G {y, x} v).card := by
  have hvh := (Finset.mem_sdiff.mp hv).1
  obtain ⟨l, hl', he, _⟩ := order_spec (h.reach v hvh)
  have hf := h.floor v hvh l hl'
  rw [he] at hf
  have hallow := allowance_le G r v 1
  by_cases hpos : 0 < (inNeighbors G P.toFinset v).card
  · obtain ⟨ha, hb⟩ := greedy.loss v hv R hR hpos
    omega
  have hlen := order_bound (hR.mono (show H \ P.toFinset ⊆ H from Finset.sdiff_subset))
  by_cases hd : δ = 0
  · by_cases e : G r v
    · have hchild := child hd v hvh e
      omega
    simp only [allowance, e, ite_false] at hf
    omega
  have he : δ = 1 := by omega
  rw [he]
  omega

noncomputable def remaining (G : V → V → Prop) (H : Finset V) (P : List V) (q : V) :=
  (ancestors G (H \ P.toFinset) q).erase q

theorem remaining_sub : remaining G H P q ⊆ H \ P.toFinset :=
  fun _ h => (mem_ancestors.mp (Finset.mem_erase.mp h).2).1

theorem Greedy.survivor (g : Greedy G H t q P)
    (two : 2 ≤ (inNeighbors G H q).card) (no : ¬ G q q) :
    (remaining G H P q).Nonempty := by
  have hlt : (inNeighbors G P.toFinset q).card < (inNeighbors G H q).card :=
    lt_of_le_of_lt g.last two
  obtain ⟨a, ha, hno⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
  have hna : a ∉ P.toFinset := fun h => hno (mem_inNeighbors.mpr ⟨h, e⟩)
  have hq : q ∈ H \ P.toFinset := Finset.mem_sdiff.mpr ⟨g.path.end_in,
    fun hm => (List.nodup_append'.mp g.path.nodup).2.2 (List.mem_toFinset.mp hm) (by simp)⟩
  have hne : a ≠ q := fun he => no (he ▸ e)
  exact ⟨a, Finset.mem_erase.mpr ⟨hne, parent_mem_ancestors
    (Finset.mem_sdiff.mpr ⟨ha, hna⟩) (self_mem_ancestors G hq) e⟩⟩

theorem remaining_count (sub : J ⊆ remaining G H P q)
    (closed : ∀ a ∈ remaining G H P q, ∀ b ∈ J, G a b → a ∈ J)
    (hv : v ∈ J) (hqy : q ≠ y) (hqx : q ≠ x) :
    (inNeighbors G H v).card + (inNeighbors G {y, x} v).card ≤
      (inNeighbors G J v).card + (inNeighbors G {q, y, x} v).card +
        (inNeighbors G P.toFinset v).card := by
  have inc : inNeighbors G H v ⊆
      (inNeighbors G J v ∪ inNeighbors G {q} v) ∪ inNeighbors G P.toFinset v := by
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    by_cases h : a ∈ P.toFinset
    · exact Finset.mem_union_right _ (mem_inNeighbors.mpr ⟨h, e⟩)
    apply Finset.mem_union_left
    by_cases he : a = q
    · exact Finset.mem_union_right _ (mem_inNeighbors.mpr ⟨Finset.mem_singleton.mpr he, e⟩)
    have hanc := parent_mem_ancestors (Finset.mem_sdiff.mpr ⟨ha, h⟩)
      (Finset.mem_erase.mp (sub hv)).2 e
    have haj := closed a (Finset.mem_erase.mpr ⟨he, hanc⟩) v hv e
    exact Finset.mem_union_left _ (mem_inNeighbors.mpr ⟨haj, e⟩)
  have eq : inNeighbors G {q, y, x} v = inNeighbors G {q} v ∪ inNeighbors G {y, x} v := by
    ext a
    simp [or_and_right]
  have dis : Disjoint (inNeighbors G {q} v) (inNeighbors G {y, x} v) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have he := Finset.mem_singleton.mp (mem_inNeighbors.mp ha).1
    subst a
    simpa [hqy, hqx] using (mem_inNeighbors.mp hb).1
  rw [eq, Finset.card_union_of_disjoint dis]
  have h1 := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (inNeighbors G J v) (inNeighbors G {q} v)
  omega

omit [DecidableEq V] in
theorem paid_three (hq : Paid G S J r q δ) (hy : Paid G S J r y (δ + 1))
    (hx : Paid G S J r x (δ + 2)) :
    ∀ l a t, [q, y, x] = l ++ a :: t → Paid G S J r a (δ + l.length) := by
  intro l a t he
  cases l with
  | nil => exact (List.cons.inj he).1 ▸ hq
  | cons i l =>
    have h := (List.cons.inj he).2
    cases l with
    | nil => exact (List.cons.inj h).1 ▸ hy
    | cons j l =>
      have h' := (List.cons.inj h).2
      cases l with
      | nil => exact (List.cons.inj h').1 ▸ hx
      | cons k l => simp at h'

theorem Profile.no_greedy (h : Profile G S r x y z D n C)
    (sub : H ⊆ fieldSet S r x) (allow : Allowed G H r x y q D)
    (ht : t ∈ H) (hδ : δ ≤ 1) (start : orderTo G H t q + 3 ≤ D)
    (child : δ = 0 → ∀ v ∈ H, G r v → orderTo G H v q + 3 ≤ D)
    (pay : ∀ P, Path G H t q (P ++ [q]) → ∀ J ⊆ H \ P.toFinset, q ∉ J →
      Paid G S J r q δ ∧ Paid G S J r y (δ + 1) ∧ Paid G S J r x (δ + 2)) :
    False := by
  have hl := h.toCounter.large h.error
  obtain ⟨hqs, _, hqx⟩ := mem_field.mp (sub allow.target)
  have hqy : q ≠ y := fun e => allow.outside (e ▸ allow.target)
  obtain ⟨P, greedy⟩ := exists_greedy (allow.reach t ht)
  obtain ⟨J, ⟨v, hv⟩, hsub, hs, closed⟩ :=
    exists_source G (greedy.survivor (allow.two hl) (h.noLoop q hqs))
  have hj : J ⊆ H \ P.toFinset := hsub.trans remaining_sub
  have hjf := (hj.trans Finset.sdiff_subset).trans sub
  have hqj : q ∉ J := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
  obtain ⟨_, l, hpath⟩ := mem_ancestors.mp (Finset.mem_erase.mp (hsub hv)).2
  obtain ⟨w, hw, tail, hp, miss⟩ := hpath.depart hv
  have hwq : w ≠ q := fun e => hqj (e ▸ hw)
  have hlen : 1 ≤ tail.length := by
    have := hp.two_vertices hwq
    rw [List.length_cons] at this
    omega
  have hdeg : ∀ b ∈ J, ∀ p, Path G J b w p →
      min (D - allowance G r b δ) (p.length + tail.length + 2) ≤
        (inNeighbors G J b).card + (inNeighbors G {q, y, x} b).card := by
    intro b hb p hpb
    have hd : List.Disjoint p tail := fun i hi hm => miss i hm (hpb.inside i hi)
    have hf := allow.remaining greedy hl hδ start child (hj hb)
      ((hpb.mono hj).continueTo hp hd)
    rw [List.length_append] at hf
    have hc := remaining_count hsub closed hb hqy hqx
    omega
  obtain ⟨hq, hy, hx⟩ := pay P greedy.path J hj hqj
  refine h.last_sender hjf hs hw hδ (A := [q, y, x]) (by simp)
    (paid_three hq hy hx) ?_ ?_
  · have hf := hdeg w hw _ (Path.singleton hw)
    rw [List.length_singleton] at hf
    have hwδ := allowance_le G r w δ
    by_cases htwo : 2 ≤ tail.length
    · have hle : (inNeighbors G {q, y, x} w).card ≤ 3 :=
        (insert_loss G {y, x} q w).trans (Nat.add_le_add_right (pair_bound G y x w) 1)
      omega
    have edge : G w q := by
      obtain ⟨a, l, he, ha, e, _⟩ := hp.uncons hwq
      have heq := (List.cons.inj he).2
      have hle : l.length ≤ 1 := by rw [← heq]; omega
      have haq : a = q := by
        by_contra hn
        have := ha.two_vertices hn
        omega
      exact haq ▸ e
    have hn : ¬ G q w := by
      intro e
      obtain ⟨hws, _, hwx⟩ := mem_field.mp (hjf hw)
      exact (h.opposite w hws q hqs edge e).elim (fun h => hwx h.1) (fun h => hqx h.1)
    rw [insert_miss hn] at hf
    have := pair_bound G y x w
    omega
  intro b hb p hpb
  have hf := hdeg b hb p hpb
  rw [show [q, y, x].toFinset = ({q, y, x} : Finset V) by simp]
  omega

end Jackson.Rooted
