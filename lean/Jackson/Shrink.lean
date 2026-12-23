import Jackson.Extension

namespace Jackson

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {W S T J K : Finset V}
  {α cost : V → ℕ} {u v y z g b : V} {d A C M f L : ℕ} {p q B : List V}

theorem lost_le (G : V → V → Prop) (S T : Finset V) (z : V) :
    (inNeighbors G S z).card ≤ (inNeighbors G T z).card + (lost G S T z).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hs,e⟩ := mem_inNeighbors.mp ha
  apply Finset.mem_union.mpr
  by_cases ht : a ∈ T
  · exact .inl (mem_inNeighbors.mpr ⟨ht,e⟩)
  · exact .inr (mem_inNeighbors.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,ht⟩,e⟩)

/-- A longer cycle outside the entrances supplied a return. It would
contradict minimality even with the two different tests on the new region. -/
theorem ReturnData.impossible
    (R : ReturnData G S J K T y v g b B q (cost u) f L)
    (a : Access G S J u y d (cost u))
    (h : Region G W α d A C S u cost) (hm : Minimal G W α d A C S)
    (hac : A ≤ C) (he : f + L = 2*d) (small : 2*L + 1 ≤ d) : False := by
  classical
  let c := fun x => if (lost G S T x).Nonempty then cost u + (lost G S T x).card else cost x
  have sub := R.sub.trans a.in_S
  have hu : u ∉ T := fun ht => (Finset.mem_erase.mp (a.sub (R.sub ht))).1 rfl
  obtain ⟨huPos,hmax⟩ := h.target_max hm
  have hA := (h.positive u h.target huPos).1
  have hJ : J ⊆ insert y J := Finset.subset_insert _ _
  have none : ∀ x, ¬ (lost G S T x).Nonempty →
      (inNeighbors G S x).card ≤ (inNeighbors G T x).card := by
    intro x hno
    have := lost_le G S T x
    rwa [Finset.not_nonempty_iff_eq_empty.mp hno, Finset.card_empty, Nat.add_zero] at this
  have reg : Region G W α d A C T v c := by
    refine ⟨sub.trans h.sub, R.region, R.target, ?_, ?_, ?_, ?_, ?_, fun hbig =>
      False.elim (hbig.not_ge hac)⟩
    · obtain ⟨l, hl⟩ := h.strong u h.target v (sub R.target)
      by_contra hn
      have avoid : ∀ x ∈ l, x ∉ T := by
        apply hl.propagate (fun w => w ∉ T) hu
        intro w hw z _ e _ hwt hzt
        have has : (lost G S T z).Nonempty :=
          ⟨w, mem_inNeighbors.mpr ⟨Finset.mem_sdiff.mpr ⟨hw,hwt⟩, e⟩⟩
        exact hn ⟨z,hzt,by simp only [c,ite_eq_left has]; omega⟩
      exact avoid v hl.end_mem R.target
    · intro z hz hzero
      by_cases has : (lost G S T z).Nonempty
      · simp only [c,ite_eq_left has] at hzero
        omega
      · simp only [c,ite_eq_right has] at hzero
        obtain ⟨ha,hdeg⟩ := h.zero z (sub hz) hzero
        exact ⟨ha,hdeg.trans (Nat.add_le_add_right (none z has) _)⟩
    · intro z hz hpos
      by_cases has : (lost G S T z).Nonempty
      · simp only [c,ite_eq_left has]
        have := h.degree h.target huPos hmax z (sub hz)
        have := lost_le G S T z
        omega
      · simp only [c,ite_eq_right has] at hpos ⊢
        obtain ⟨ha,hdeg⟩ := h.positive z (sub hz) hpos
        exact ⟨ha,hdeg.trans (Nat.add_le_add_right (none z has) _)⟩
    · intro z p hpos hp
      obtain ⟨l,hl,lf⟩ := R.long b R.approach.end_mem R.last
      obtain ⟨r, hr, hlen, clear⟩ := R.extend hp hl lf
      by_cases has : (lost G S T z).Nonempty
      · simp only [c,ite_eq_left has]
        obtain ⟨x,t,ht,e,htlen,htB,hsub,hk⟩ := R.prefix hp.start_in has
        by_cases hx : x ∈ K
        · obtain ⟨l',hl',lf'⟩ := R.long x (hsub _ ht.end_mem) hx
          obtain ⟨r',hr',hlen',_⟩ := R.extend hp hl' lf'
          have := a.ceiling (q := r') ⟨z,x,hr',e⟩
          have := R.short
          omega
        · have hd : List.Disjoint t r :=
            fun w hw hrw => hx (hk w hw (clear w hrw (hsub w hw)))
          have := a.bound (ht.append (hr.mono hJ) e hd)
          rw [List.length_append] at this
          omega
      · simp only [c,ite_eq_right has] at hpos ⊢
        have := h.freeEnd hpos (hr.mono a.in_S)
        omega
    · intro z w p hpos hp
      by_cases has : (lost G S T z).Nonempty
      · simp only [c,ite_eq_left has]
        obtain ⟨x,t,ht,e,htlen,_,hsub,_⟩ := R.prefix hp.start_in has
        have hd : List.Disjoint t p :=
          fun i hi hip => (R.apart i (hp.inside i hip)).2 (hsub i hi)
        have := a.bound (ht.append (hp.mono (R.sub.trans hJ)) e hd)
        rw [List.length_append] at this
        omega
      · simp only [c,ite_eq_right has] at hpos ⊢
        exact h.freeEnd hpos (hp.mono sub)
  exact (Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr ⟨u,h.target,hu⟩)).not_ge
    (hm reg)

end Jackson
