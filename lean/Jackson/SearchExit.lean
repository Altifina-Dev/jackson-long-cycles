import Jackson.Entrance
import Jackson.Regular

/-! Maximize an exit region among sets whose complement still
contains a subgraph with the required minimum outdegree. -/

namespace Jackson.Search

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {D C H K : Finset V}
  {x y v : V} {k q L : ℕ}

structure ExitSetup (G : V → V → Prop) (D H : Finset V) (x : V) (k q L : ℕ) : Prop where
  sub : H ⊆ D
  nonempty : H.Nonempty
  degree : ∀ v ∈ H, q ≤ (outNeighbors G H v).card
  bound : ∀ ⦃K y r p⦄, K ⊆ H → Strong G K →
    (∀ v ∈ K, (outNeighbors G (H \ K) v).card + q ≤ k) →
    Entrance G H K y r p → p.length ≤ L
  first : ∀ ⦃K⦄, K ⊆ H → K.Nonempty → Strong G K →
    (∀ v ∈ K, (outNeighbors G (H \ K) v).card + q ≤ k) →
    ∃ s ∈ K, ∃ t, Path G D s x (s::t) ∧ ∀ v ∈ t, v ∉ K

structure Region (G : V → V → Prop) (D C : Finset V) (x : V) (q : ℕ) : Prop where
  sub : C ⊆ D
  root : x ∈ C
  exit : ∀ v ∈ C, ∃ p, Path G C v x p
  witness : ∃ K ⊆ D \ C, K.Nonempty ∧ ∀ v ∈ K, q ≤ (outNeighbors G K v).card

theorem initial (hx : x ∈ D) (ho : Oriented G)
    (deg : ∀ a ∈ D, k ≤ (outNeighbors G D a).card) (hq : q < k) :
    Region G D {x} x q := by
  obtain ⟨y, hy⟩ := card_pos.mp ((show 0 < k by omega).trans_le (deg x hx))
  obtain ⟨hy, e⟩ := mem_outNeighbors.mp hy
  refine ⟨singleton_subset_iff.mpr hx, mem_singleton_self _, ?_, D \ {x}, Subset.rfl,
    ⟨y, mem_sdiff.mpr ⟨hy, by simp only [mem_singleton]; exact fun he => ho e (he ▸ e)⟩⟩, ?_⟩
  · intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨_, Path.singleton (mem_singleton_self _)⟩
  · intro v hv
    have sub : outNeighbors G D v ⊆ insert x (outNeighbors G (D \ {x}) v) := by
      intro a ha
      obtain ⟨ha, e⟩ := mem_outNeighbors.mp ha
      by_cases he : a = x
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (mem_outNeighbors.mpr
        ⟨mem_sdiff.mpr ⟨ha, by simpa using he⟩, e⟩)
    have := (deg v (mem_sdiff.mp hv).1).trans ((card_le_card sub).trans (card_insert_le _ _))
    omega

namespace Region

variable (R : Region G D C x q)
include R

theorem enlarge (hv : v ∈ D \ C) (hy : y ∈ C) (e : G v y)
    (sub : K ⊆ D \ C) (hne : K.Nonempty) (avoid : v ∉ K)
    (deg : ∀ u ∈ K, q ≤ (outNeighbors G K u).card) : Region G D (insert v C) x q := by
  obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
  refine ⟨insert_subset hv R.sub, mem_insert_of_mem R.root, ?_, K, ?_, hne, deg⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · obtain ⟨p, hp⟩ := R.exit y hy
      exact ⟨_, (hp.mono (subset_insert _ _)).cons (mem_insert_self _ _) e
        (fun h => hn (hp.inside _ h))⟩
    · obtain ⟨p, hp⟩ := R.exit a ha
      exact ⟨p, hp.mono (subset_insert _ _)⟩
  · intro a ha
    obtain ⟨had, hac⟩ := mem_sdiff.mp (sub ha)
    exact mem_sdiff.mpr ⟨had, fun h => (mem_insert.mp h).elim
      (fun he => avoid (he ▸ ha)) hac⟩

theorem degree (best : ∀ U, Region G D U x q → U.card ≤ C.card)
    (deg : ∀ a ∈ D, k ≤ (outNeighbors G D a).card) (hq : q < k) (v) (hv : v ∈ D \ C) :
    q ≤ (outNeighbors G (D \ C) v).card := by
  by_contra hn
  obtain ⟨K, sub, hne, good⟩ := R.witness
  have avoid : v ∉ K := by
    intro h
    apply hn
    apply (good v h).trans
    apply card_le_card
    intro a ha
    obtain ⟨ha, e⟩ := mem_outNeighbors.mp ha
    exact mem_outNeighbors.mpr ⟨sub ha, e⟩
  have ex : ∃ y ∈ C, G v y := by
    by_contra h
    apply hn
    apply hq.le.trans
    apply (deg v (mem_sdiff.mp hv).1).trans
    apply card_le_card
    intro a ha
    obtain ⟨ha, e⟩ := mem_outNeighbors.mp ha
    exact mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨ha, fun hc => h ⟨a,hc,e⟩⟩, e⟩
  obtain ⟨y, hy, e⟩ := ex
  have := best _ (R.enlarge hv hy e sub hne avoid good)
  rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at this
  omega

theorem edge (best : ∀ U, Region G D U x q → U.card ≤ C.card)
    (hs : Strong G D) (deg : ∀ a ∈ D, k ≤ (outNeighbors G D a).card)
    (sub : K ⊆ D \ C) (hne : K.Nonempty)
    (loss : ∀ v ∈ K, (outNeighbors G ((D \ C) \ K) v).card + q ≤ k) :
    ∃ s ∈ K, ∃ y ∈ C, G s y := by
  by_contra hn
  have good (v) (hv : v ∈ K) : q ≤ (outNeighbors G K v).card := by
    have cover : outNeighbors G D v ⊆ outNeighbors G K v ∪
        outNeighbors G ((D \ C) \ K) v := by
      intro y hy
      obtain ⟨hy, e⟩ := mem_outNeighbors.mp hy
      by_cases h : y ∈ K
      · exact mem_union_left _ (mem_outNeighbors.mpr ⟨h,e⟩)
      have out : y ∉ C := fun hc => hn ⟨v,hv,y,hc,e⟩
      exact mem_union_right _ (mem_outNeighbors.mpr
        ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy,out⟩, h⟩,e⟩)
    have := (deg v (mem_sdiff.mp (sub hv)).1).trans
      ((card_le_card cover).trans (card_union_le _ _))
    have := loss v hv
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨p, hp⟩ := hs w (mem_sdiff.mp (sub hw)).1 x (R.sub R.root)
  have ex : ∃ u ∈ D \ C, ∃ y ∈ C, G u y := by
    by_contra h
    have miss : ∀ a ∈ p, a ∉ C := by
      apply hp.propagate (fun a => a ∉ C) (mem_sdiff.mp (sub hw)).2
      intro a ha b _ e _ hna hb
      exact h ⟨a,mem_sdiff.mpr ⟨ha,hna⟩,b,hb,e⟩
    exact miss _ hp.end_mem R.root
  obtain ⟨v, hv, y, hy, e⟩ := ex
  have avoid : v ∉ K := fun h => hn ⟨v,h,y,hy,e⟩
  have := best _ (R.enlarge hv hy e sub ⟨w,hw⟩ avoid good)
  rw [card_insert_of_notMem (mem_sdiff.mp hv).2] at this
  omega

end Region

/-- The exit observation and the initial path leaving any sufficiently
closed strong subset, including a sink of H. -/
theorem exit_setup (hs : Strong G D) (hx : x ∈ D) (ho : Oriented G)
    (deg : ∀ a ∈ D, k ≤ (outNeighbors G D a).card)
    (cap : ∀ a p, Path G D a x p → p.length ≤ L) (hq : q < k) :
    ∃ H, ExitSetup G D H x k q L := by
  obtain ⟨C, R, best⟩ := Circle.longest_of_bounded (fun C => Region G D C x q)
    Finset.card D.card ⟨_, initial hx ho deg hq⟩ (fun _ h => card_le_card h.sub)
  have nonempty : (D \ C).Nonempty := by
    obtain ⟨K, sub, ⟨v,hv⟩, _⟩ := R.witness
    exact ⟨v, sub hv⟩
  refine ⟨D \ C, sdiff_subset, nonempty, R.degree best deg hq, ?_, ?_⟩
  · intro K y r p sub strong loss hp
    obtain ⟨s, hs, w, hw, e⟩ := R.edge best ‹Strong G D› deg sub ⟨r,hp.target⟩ loss
    obtain ⟨q, hq⟩ := strong r hp.target s hs
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hq.first
    have dis : List.Disjoint p l := by
      intro a ha hl
      have he := hp.only a ha (hq.inside a (.tail _ hl))
      exact (List.nodup_cons.mp hq.nodup).1 (he ▸ hl)
    have hpre := hp.toPath.continueTo (hq.mono sub) dis
    obtain ⟨t, ht⟩ := R.exit w hw
    have dt : List.Disjoint (p ++ l) t := fun _ h h' =>
      (mem_sdiff.mp (hpre.inside _ h)).2 (ht.inside _ h')
    have := cap _ _ ((hpre.mono sdiff_subset).append (ht.mono R.sub) e dt)
    rw [List.length_append, List.length_append] at this
    omega
  · intro K sub ne _ loss
    obtain ⟨s, hs, w, hw, e⟩ := R.edge best ‹Strong G D› deg sub ne loss
    obtain ⟨t, ht⟩ := R.exit w hw
    obtain ⟨hsd, hsn⟩ := mem_sdiff.mp (sub hs)
    exact ⟨s, hs, t, (ht.mono R.sub).cons hsd e (fun h => hsn (ht.inside _ h)),
      fun v hv h => (mem_sdiff.mp (sub h)).2 (ht.inside v hv)⟩

end Jackson.Search
