import Jackson.RootedRestore

/-!
# Consequences of the uniform path bound at the minimum

A large minimum internal degree would give a long path from the first
vertex reached in a source. The error here is the same one as in the
short-path hypothesis. This leaves two vertices of slack.
-/

namespace Jackson.Rooted

/-- The finite range of the uniform consequence of the search in §4. -/
def Uniform (V : Type*) (n C : ℕ) : Prop :=
  ∀ ⦃G : V → V → Prop⦄ ⦃S : Finset V⦄ ⦃t : ℕ⦄, Oriented G → Strong G S →
    0 < t → t ≤ n → (∀ v ∈ S, t ≤ (inNeighbors G S v).card) →
    ∀ u ∈ S, ∃ v p, Path G S u v p ∧ 2 * t ≤ p.length + C

variable {V : Type*} {G : V → V → Prop} {S J : Finset V}
variable {r x a b u v : V} {p q : List V} {n C D t : ℕ}

theorem Uniform.on_subset (search : Uniform V n C)
    (hor : ∀ a ∈ J, ∀ b ∈ J, G a b → ¬ G b a) (hs : Strong G J)
    (ht : 0 < t) (htn : t ≤ n) (deg : ∀ v ∈ J, t ≤ (inNeighbors G J v).card)
    (hu : u ∈ J) : ∃ v p, Path G J u v p ∧ 2 * t ≤ p.length + C := by
  let H := fun a b => a ∈ J ∧ b ∈ J ∧ G a b
  have ho : Oriented H := fun a b h h' => hor a h.1 b h.2.1 h.2.2 h'.2.2
  have hstrong : Strong H J := by
    intro a ha b hb
    obtain ⟨p, hp⟩ := hs a ha b hb
    exact ⟨p, hp.change_arcs (fun _ hi k hk _ e => ⟨hi, hp.inside k hk, e⟩)⟩
  have hdeg : ∀ v ∈ J, t ≤ (inNeighbors H J v).card := by
    intro v hv
    have hsub : inNeighbors G J v ⊆ inNeighbors H J v := by
      intro a ha
      obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
      exact mem_inNeighbors.mpr ⟨ha, ha, hv, e⟩
    exact (deg v hv).trans (Finset.card_le_card hsub)
  obtain ⟨v, p, hp, hlen⟩ := search ho hstrong ht htn hdeg u hu
  exact ⟨v, p, hp.change_arcs (fun _ _ _ _ _ e => e.2.2), hlen⟩

/-- This applies also to a set containing the root, provided it avoids x. -/
theorem Counter.internal (h : Counter G S r x D n C) (hC : 100 ≤ C)
    (search : Uniform V n C) (hj : J.Nonempty) (sub : J ⊆ S) (hx : x ∉ J) :
    ∃ v ∈ J, (inNeighbors G J v).card ≤ D - 20 := by
  by_contra hn
  obtain ⟨A, ⟨v, hv⟩, hsub, hs, closed⟩ := exists_source G hj
  have hdeg : ∀ w ∈ A, D - 19 ≤ (inNeighbors G A w).card := by
    intro w hw
    have hin : inNeighbors G J w ⊆ inNeighbors G A w := by
      intro a ha
      obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
      exact mem_inNeighbors.mpr ⟨closed a ha w hw e, e⟩
    have hlt : ¬ (inNeighbors G J w).card ≤ D - 20 := fun he => hn ⟨w, hsub hw, he⟩
    exact le_trans (by omega : D - 19 ≤ (inNeighbors G J w).card) (Finset.card_le_card hin)
  have has := hsub.trans sub
  obtain ⟨p, hp⟩ := h.reaches v (has hv)
  obtain ⟨u, l, hl⟩ := hp.enter hv
  have hor := h.toBase.oriented_away has (fun hm => hx (hsub hm))
  have hlarge := h.large hC
  obtain ⟨w, q, hq, hle⟩ := search.on_subset hor hs (by omega : 0 < D - 19)
    ((Nat.sub_le _ _).trans h.upper) hdeg hl.target
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hq.first
  have hd : List.Disjoint l t := by
    intro a ha hat
    have he := hl.only a ha (hq.inside a (.tail _ hat))
    exact hq.nodup.notMem (he ▸ hat)
  have hshort := h.short (hl.toPath.continueTo (hq.mono has) hd)
  have hpos := hl.toPath.positive
  rw [List.length_append] at hshort
  rw [List.length_cons] at hle
  omega

theorem Counter.three (h : Counter G S r x D n C) (hC : 100 ≤ C)
    (hv : v ∈ S) (hvr : v ≠ r) (hvx : v ≠ x) :
    3 ≤ (inNeighbors G S v).card := by
  obtain ⟨p, hp⟩ := h.strong v hv r h.root
  have hf := h.floor hvr hp
  obtain ⟨a, q, rfl, hq, e, _⟩ := hp.unsnoc hvr
  have he := h.only a hq.end_in e
  subst a
  have := hq.two_vertices hvx
  have hlarge := h.large hC
  rw [List.length_append, List.length_singleton] at hf
  omega

end Jackson.Rooted
