import Jackson.Rooted

/-!
# Restoring a missing parent (§5.1)

For each vertex that can be entered after a sufficiently long approach,
we may restore one missing parent. The old root lies outside the chosen
set and can represent the new root in the comparison. If only the proposed
parent can be entered, we root the comparison there instead.
-/

namespace Jackson

variable {V : Type*} {G H : V → V → Prop} {S J T : Finset V}
variable {r x a b u v : V} {p q : List V} {n C D j : ℕ}

theorem Path.uncons (hp : Path G S u v p) (hne : u ≠ v) :
    ∃ a q, p = u :: q ∧ Path G S a v q ∧ G u a ∧ u ∉ q := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  cases l with
  | nil => exact False.elim (hne (Option.some.inj hp.last))
  | cons a t =>
    exact ⟨a, a :: t, rfl, Path.suffix (p := [u]) hp,
      (List.isChain_cons_cons.mp hp.chain).1, hp.nodup.notMem⟩

namespace Rooted

theorem Base.oriented_away (h : Base G S r x D)
    (sub : J ⊆ S) (hx : x ∉ J) :
    ∀ a ∈ J, ∀ b ∈ J, G a b → ¬ G b a := by
  intro a ha b hb e e'
  rcases h.opposite a (sub ha) b (sub hb) e e' with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hx ha
  · exact hx hb

def Approach (G : V → V → Prop) (S J : Finset V) (r v : V) (j : ℕ) : Prop :=
  ∃ a p, Path G S r a p ∧ (∀ b ∈ p, b ∉ J) ∧ 2 * j + 1 ≤ p.length ∧ G a v

def restore (G : V → V → Prop) (J T : Finset V) (r u : V) : V → V → Prop :=
  fun a b => (a ∈ J ∧ b ∈ J ∧ G a b) ∨ (a = u ∧ b = r) ∨
    (a = r ∧ b ∈ T ∧ b ≠ u)

theorem restore_oriented
    (hor : ∀ a ∈ J, ∀ b ∈ J, G a b → ¬ G b a)
    (hr : r ∉ J) (hu : u ∈ J) (sub : T ⊆ J) : Oriented (restore G J T r u) := by
  intro a b e e'
  rcases e with ⟨ha, hb, e⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb, hbu⟩
  · rcases e' with ⟨_, _, e'⟩ | ⟨_, he⟩ | ⟨he, _⟩
    · exact hor _ ha _ hb e e'
    · exact hr (he ▸ ha)
    · exact hr (he ▸ hb)
  · rcases e' with ⟨h, _⟩ | ⟨he, _⟩ | ⟨_, _, h⟩
    · exact hr h
    · exact hr (he.symm ▸ hu)
    · exact h rfl
  · rcases e' with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hr h
    · exact hbu h
    · exact hr (h ▸ sub hb)

theorem internal_path (hp : Path G J a b p) (T : Finset V) (r u : V) :
    Path (restore G J T r u) J a b p :=
  hp.change_arcs (fun _ hi k hk _ e => .inl ⟨hi, hp.inside k hk, e⟩)

theorem unrestored_path (hp : Path (restore G J T r u) S a b p) (no : r ∉ p)
    (sub : ∀ v ∈ p, v ∈ J) : Path G J a b p := by
  have hj : Path (restore G J T r u) J a b p := { hp with inside := sub }
  refine { hj with chain := hj.chain.imp_of_mem_imp ?_ }
  intro i k hi hk e
  rcases e with ⟨_, _, e⟩ | ⟨_, he⟩ | ⟨he, _⟩
  · exact e
  · exact False.elim (no (he ▸ hk))
  · exact False.elim (no (he ▸ hi))

theorem restored_internal (hr : r ∉ J) (hv : v ∈ J) :
    inNeighbors (restore G J T r u) J v = inNeighbors G J v := by
  ext a
  simp only [mem_inNeighbors]
  constructor
  · rintro ⟨ha, (⟨_, _, e⟩ | ⟨_, he⟩ | ⟨he, _⟩)⟩
    · exact ⟨ha, e⟩
    · exact False.elim (hr (he ▸ hv))
    · exact False.elim (hr (he ▸ ha))
  exact fun h => ⟨h.1, Or.inl ⟨h.1, hv, h.2⟩⟩

variable [DecidableEq V]

theorem restored_lower (hr : r ∉ J) (hv : v ∈ J) (hne : v ≠ u) :
    (inNeighbors G J v).card + (if v ∈ T then 1 else 0) ≤
      (inNeighbors (restore G J T r u) (insert r J) v).card := by
  have sub : inNeighbors G J v ⊆ inNeighbors (restore G J T r u) (insert r J) v := by
    intro a ha
    obtain ⟨h, e⟩ := mem_inNeighbors.mp ha
    exact mem_inNeighbors.mpr ⟨Finset.mem_insert_of_mem h, Or.inl ⟨h, hv, e⟩⟩
  split
  next h =>
    have hsub : insert r (inNeighbors G J v) ⊆ inNeighbors (restore G J T r u) (insert r J) v :=
      Finset.insert_subset_iff.mpr ⟨mem_inNeighbors.mpr
        ⟨Finset.mem_insert_self _ _, .inr (.inr ⟨rfl, h, hne⟩)⟩, sub⟩
    have hnot : r ∉ inNeighbors G J v := fun h => hr (mem_inNeighbors.mp h).1
    simpa only [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub
  next => exact Finset.card_le_card sub

theorem restore_strong (hs : Strong G J) (hr : r ∉ J) (hu : u ∈ J)
    (sub : T ⊆ J) (ha : a ∈ T) (hne : a ≠ u) :
    Strong (restore G J T r u) (insert r J) := by
  let H := restore G J T r u
  have hsub : J ⊆ insert r J := fun _ h => Finset.mem_insert_of_mem h
  have hroot := Finset.mem_insert_self r J
  have toRoot : ∀ v ∈ insert r J, ∃ p, Path H (insert r J) v r p := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨_, Path.singleton hroot⟩
    obtain ⟨p, hp⟩ := hs v hv u hu
    exact ⟨_, ((internal_path hp T r u).mono hsub).snoc hroot (.inr (.inl ⟨rfl, rfl⟩))
      (fun h => hr (hp.inside r h))⟩
  have fromRoot : ∀ v ∈ insert r J, ∃ p, Path H (insert r J) r v p := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨_, Path.singleton hroot⟩
    obtain ⟨p, hp⟩ := hs a (sub ha) v hv
    exact ⟨_, ((internal_path hp T r u).mono hsub).cons hroot (.inr (.inr ⟨rfl, ha, hne⟩))
      (fun h => hr (hp.inside r h))⟩
  intro v hv w hw
  obtain ⟨_, hp⟩ := toRoot v hv
  obtain ⟨_, hq⟩ := fromRoot w hw
  exact hp.reach_append hq

theorem restored_floor (hr : r ∉ J) (hu : u ∈ J) (sub : T ⊆ J)
    (parent : 2 ≤ (inNeighbors G J u).card)
    (floor : ∀ ⦃v p⦄, v ≠ u → Path G J v u p →
      min (D - j) (p.length + 1) ≤ (inNeighbors G J v).card + if v ∈ T then 1 else 0) :
    Floor (restore G J T r u) (insert r J) r (D - j) := by
  have only : ∀ a ∈ insert r J, restore G J T r u a r → a = u := by
    rintro a _ (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩)
    · exact False.elim (hr h)
    · exact h
    exact False.elim (hr (sub h))
  intro v p hne hp
  by_cases hvu : v = u
  · subst v
    have hsub : inNeighbors G J u ⊆ inNeighbors (restore G J T r u) (insert r J) u := by
      intro a ha
      obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
      exact mem_inNeighbors.mpr ⟨Finset.mem_insert_of_mem ha, .inl ⟨ha, hu, e⟩⟩
    rw [return_two only hne hp]
    exact (min_le_right _ _).trans (parent.trans (Finset.card_le_card hsub))
  obtain ⟨a, q, rfl, hq, e, hnot⟩ := hp.unsnoc hne
  have he := only a hq.end_in e
  subst a
  have hq' := unrestored_path hq hnot (fun b hb =>
    (Finset.mem_insert.mp (hq.inside b hb)).resolve_left (fun h => hnot (h ▸ hb)))
  rw [List.length_append, List.length_singleton]
  exact (floor hvu hq').trans (restored_lower hr hq'.start_in hvu)

omit [DecidableEq V] in
theorem Approach.lift (ha : Approach G S J r a j) (sub : J ⊆ S)
    (hp : Path G J a v p) :
    ∃ q, Path G S r v q ∧ p.length + (2 * j + 1) ≤ q.length := by
  obtain ⟨w, q, hq, miss, len, e⟩ := ha
  have hd : List.Disjoint q p := fun b hb hm => miss b hb (hp.inside b hm)
  exact ⟨_, hq.append (hp.mono sub) e hd, by rw [List.length_append]; omega⟩

/-- Restore precisely one parent per designated vertex. The approach
used to lift a path may depend on the first child of the new root. -/
theorem Minimum.restore_parent (h : Minimum G S r x D n C)
    (hdeg : 2 ≤ D - j) (sub : J ⊆ S) (hr : r ∉ J) (hx : x ∉ J)
    (hs : Strong G J) (hu : u ∈ J) (ht : T.Nonempty) (htj : T ⊆ J)
    (approach : ∀ v ∈ T, Approach G S J r v j)
    (parent : 2 ≤ (inNeighbors G J u).card)
    (floor : ∀ ⦃v p⦄, v ≠ u → Path G J v u p →
      min (D - j) (p.length + 1) ≤ (inNeighbors G J v).card + if v ∈ T then 1 else 0) :
    False := by
  have hor := restore_oriented (h.toBase.oriented_away sub hx) hr hu htj
  have hsmall : (insert r J).card < S.card := by
    have hsub : insert r J ⊆ S.erase x := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_erase.mpr ⟨h.distinct.symm, h.root⟩
      exact Finset.mem_erase.mpr ⟨fun e => hx (e ▸ ha), sub ha⟩
    exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem h.parent)
  have hsize : 2 ≤ J.card := parent.trans (Finset.card_le_card (show inNeighbors G J u ⊆ J
    from fun _ hm => (mem_inNeighbors.mp hm).1))
  by_cases hex : ∃ a ∈ T, a ≠ u
  · obtain ⟨a, ha, hne⟩ := hex
    have hsize' : 2 ≤ (insert r J).card :=
      hsize.trans (Finset.card_le_card (fun _ h => Finset.mem_insert_of_mem h))
    refine h.compare hdeg hor (restore_strong hs hr hu htj ha hne) hsize' hsmall
      (Finset.mem_insert_self _ _) (restored_floor hr hu htj parent floor) ?_
    intro v p hp
    by_cases hrv : r = v
    · subst v
      obtain ⟨w, q, hq, _, hlen, _⟩ := approach a ha
      refine ⟨w, q, hq, ?_⟩
      rw [hp.same_ends, List.length_singleton, Nat.add_comm]
      exact hlen
    obtain ⟨b, q, rfl, hq, e, hnot⟩ := hp.uncons hrv
    have hb : b ∈ T := by
      rcases e with ⟨h', _⟩ | ⟨he, _⟩ | ⟨_, hb, _⟩
      · exact False.elim (hr h')
      · exact False.elim (hr (he.symm ▸ hu))
      exact hb
    have hq' := unrestored_path hq hnot (fun c hc =>
      (Finset.mem_insert.mp (hq.inside c hc)).resolve_left (fun h => hnot (h ▸ hc)))
    obtain ⟨l, hl, hle⟩ := (approach b hb).lift sub hq'
    exact ⟨v, l, hl, by rw [List.length_cons]; omega⟩
  · obtain ⟨a, ha⟩ := ht
    have hau : a = u := by by_contra hn; exact hex ⟨a, ha, hn⟩
    subst a
    have hs' : Strong (restore G J T r u) J := by
      intro a ha b hb
      obtain ⟨p, hp⟩ := hs a ha b hb
      exact ⟨p, internal_path hp T r u⟩
    have hlt : J.card < S.card := (Finset.card_le_card
      (show J ⊆ insert r J from fun _ h => Finset.mem_insert_of_mem h)).trans_lt hsmall
    refine h.compare hdeg hor hs' hsize hlt hu ?_ ?_
    · intro v p hne hp
      have hno : v ∉ T := fun hv => hex ⟨v, hv, hne⟩
      have hp' := unrestored_path hp (fun h => hr (hp.inside _ h)) hp.inside
      have hf := floor hne hp'
      rw [ite_eq_right hno] at hf
      rw [restored_internal hr hp.start_in]
      omega
    · intro v p hp
      have hp' := unrestored_path hp (fun h => hr (hp.inside _ h)) hp.inside
      obtain ⟨q, hq, hle⟩ := (approach u ha).lift sub hp'
      exact ⟨v, q, hq, by omega⟩

end Rooted
end Jackson
