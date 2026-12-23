import Jackson.Saving
import Jackson.Traversal

/-! The two bounds of (2) and the two roots, before searching for groups. -/
namespace Jackson

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {W S J : Finset V}
  {α cost : V → ℕ} {u r x y : V} {d A C M : ℕ}

structure Access (G : V → V → Prop) (S J : Finset V) (u y : V) (d M : ℕ) : Prop where
  nonempty : J.Nonempty
  sub : J ⊆ S.erase u
  strong : Strong G J
  parent : y ∈ S
  outside : y ∉ J
  sends : ∃ z ∈ J, G y z
  only : ∀ w ∈ S, ∀ b ∈ J, G w b → w ∈ J ∨ w = y
  after : ∀ z ∈ J, ∀ v ∈ J.erase z, ∃ p, Path G (insert y (J.erase z)) y v p
  bound : ∀ ⦃v p⦄, Path G (insert y J) y v p → M + p.length < 2*d

theorem Region.access (h : Region G W α d A C S u cost)
    (hm : Minimal G W α d A C S) (hor : Oriented G) :
    ∃ J y, Access G S J u y d (cost u) := by
  obtain ⟨J,y,hj,hs,hstr,hy,ho,send,only,avoid,after⟩ :=
    exists_access h.strong h.target (h.size hm hor)
  refine ⟨J,y,hj,hs,hstr,hy,ho,send,only,after,?_⟩
  intro v p hp
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hp.first
  obtain ⟨q,hq⟩ := h.strong u h.target y hy
  have sub : insert y J ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hy,hs.trans (Finset.erase_subset _ _)⟩
  have dis : List.Disjoint q l := by
    intro w hw hl
    have := Finset.mem_insert.mp (hp.inside w (.tail _ hl))
    exact avoid q hq w hw (this.resolve_left fun he =>
      (List.nodup_cons.mp hp.nodup).1 (he ▸ hl))
  have e := h.freeEnd (h.target_max hm).1 (hq.continueTo (hp.mono sub) dis)
  have := hq.positive
  simp only [List.length_append, List.length_cons] at e ⊢
  omega

theorem Access.in_S (a : Access G S J u y d M) : J ⊆ S :=
  a.sub.trans (Finset.erase_subset _ _)

theorem Access.degree (a : Access G S J u y d (cost u))
    (h : Region G W α d A C S u cost) (hm : Minimal G W α d A C S) (hx : x ∈ J) :
    d ≤ (inNeighbors G J x).card + cost u := by
  have := h.saved hm (a.in_S hx) (Finset.mem_erase.mp (a.sub hx)).1
  have := inDegree_loss G y a.only hx
  omega

theorem Access.from_child (a : Access G S J u y d M) (e : G y x)
    {z p} (hp : Path G J x z p) : M + p.length + 2 ≤ 2*d := by
  have hsub : J ⊆ insert y J := Finset.subset_insert _ _
  have hn : y ∉ p := fun hy => a.outside (hp.inside _ hy)
  have := a.bound ((hp.mono hsub).cons (Finset.mem_insert_self _ _) e hn)
  simp only [List.length_cons] at this
  omega

theorem Access.ceiling (a : Access G S J u y d M) {q} (hc : Cycle G J q) :
    M + q.length + 2 ≤ 2*d := by
  obtain ⟨x,hx,e⟩ := a.sends
  obtain ⟨_,_,hp,hlen⟩ := a.strong.through_cycle hx hc
  have := a.from_child e hp
  omega

/-- All path and degree hypotheses in the reversed direction, prior to the
group search. Both roots are fixed uniformly over deficient vertices. -/
structure Window (D : V → V → Prop) (J : Finset V) (k M : ℕ) : Prop where
  orient : Oriented D
  strong : Strong D J
  pos : 0 < M
  degree : ∀ x ∈ J, k+1 ≤ (outNeighbors D J x).card + M
  short : ∃ t ∈ J, ∀ x p, Path D J x t p → M + p.length ≤ 2*k
  roots : ∃ a ∈ J, ∃ b ∈ J, ∀ z ∈ J, (outNeighbors D J z).card < k →
    (∀ p, Path D J a z p → p.length ≤ k+1) ∨ (∀ p, Path D J b z p → p.length ≤ k+1)
  ceiling : ∀ q, Cycle D J q → M + q.length ≤ 2*k

theorem Access.reverse (a : Access G S J u y (d+1) (cost u))
    (ht : Target G W r α (d+1) A) (h : Region G W α (d+1) A C S u cost)
    (hm : Minimal G W α (d+1) A C S) : Window (flip G) J d (cost u) := by
  refine ⟨fun _ _ e => ht.orient e, ?_, (h.target_max hm).1,
    fun _ hx => a.degree h hm hx, ?_, ?_, ?_⟩
  · intro x hx z hz
    obtain ⟨_, hp⟩ := a.strong z hz x hx
    exact ⟨_, hp.reverse⟩
  · obtain ⟨x,hx,e⟩ := a.sends
    refine ⟨x,hx,?_⟩
    intro z p hp
    have := a.from_child e hp.reverse
    simp only [List.length_reverse] at this
    omega
  · obtain ⟨v,hv,w,hw,roots⟩ := h.two_roots ht a.nonempty a.in_S a.only
    refine ⟨v,hv,w,hw,?_⟩
    intro z hz hsmall
    rcases roots z hz hsmall with b | b
    · exact .inl (fun p hp => by simpa using b _ hp.reverse)
    · exact .inr (fun p hp => by simpa using b _ hp.reverse)
  · intro q hc
    have := a.ceiling hc.reverse
    simp only [List.length_reverse] at this
    omega

end Jackson
