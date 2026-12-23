import Jackson.Descent

/-! The saved unit, the uniform rooted estimate and the two fixed departures. -/
namespace Jackson

variable {V : Type*} {G : V → V → Prop} {W S J : Finset V}
  {α cost : V → ℕ} {u r x y : V} {d A C : ℕ}

/-- Finite form of the rooted estimate of §5, with a common error up to d. -/
def RootedEstimate (G : V → V → Prop) (d C : ℕ) : Prop :=
  ∀ ⦃S : Finset V⦄ ⦃u : V⦄ ⦃t : ℕ⦄, Strong G S → 2 ≤ S.card → u ∈ S → 0 < t → t ≤ d →
    (∀ ⦃x p⦄, x ≠ u → Path G S x u p → min t p.length ≤ (inNeighbors G S x).card) →
    ∃ y p, Path G S u y p ∧ 2*t ≤ p.length + C

variable (h : Region G W α d A C S u cost) (hm : Minimal G W α d A C S)

include h hm in
theorem Region.target_max : 0 < cost u ∧ ∀ z ∈ S, cost z ≤ cost u := by
  obtain ⟨x, hx, hp, hmax⟩ := h.exists_max
  obtain rfl := h.only_max hm hx hp hmax
  exact ⟨hp, hmax⟩

include h hm in
theorem Region.saved (hx : x ∈ S) (hne : x ≠ u) :
    d + 1 ≤ (inNeighbors G S x).card + cost u := by
  obtain ⟨hp, hmax⟩ := h.target_max hm
  by_cases he : cost x = 0
  · have := (h.positive u h.target hp).1
    obtain ⟨_,_⟩ := h.zero x hx he
    omega
  · have hpos := Nat.pos_of_ne_zero he
    have hlt : cost x < cost u := by
      refine lt_of_le_of_ne (hmax x hx) ?_
      intro eq
      exact hne (h.only_max hm hx hpos (fun z hz => (hmax z hz).trans_eq eq.symm))
    have := (h.positive x hx hpos).2
    omega

include h hm in
theorem Region.size (hor : Oriented G) : 2 ≤ S.card := by
  classical
  have hp := (h.target_max hm).1
  have hb := h.fixedEnd hp (Path.singleton h.target)
  have hc := (h.positive u h.target hp).2
  have sub : inNeighbors G S u ⊆ S.erase u := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_inNeighbors.mp hz
    refine Finset.mem_erase.mpr ⟨?_, hz⟩
    rintro rfl
    exact hor e e
  have hs := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem h.target] at hs
  change cost u + 1 ≤ d at hb
  omega

include h hm in
theorem Region.small (hor : Oriented G) (est : RootedEstimate G d C) :
    A ≤ C ∧ cost u < 3*C := by
  have hp := (h.target_max hm).1
  have ha := (h.positive u h.target hp).1
  have hd := h.fixedEnd hp (Path.singleton h.target)
  change cost u + 1 ≤ d at hd
  have bound : ∀ t, t ≤ d → (A ≤ C → t ≤ d-C) → 2*t + cost u < 2*d + C := by
    intro t ht ht'
    by_cases hzero : t = 0
    · omega
    have cond : ∀ ⦃z p⦄, z ≠ u → Path G S z u p →
        min t p.length ≤ (inNeighbors G S z).card := by
      intro z p _ hpath
      have hz := hpath.start_in
      by_cases he : cost z = 0
      · obtain ⟨hlt, hdegree⟩ := h.zero z hz he
        by_cases hbig : C < A ∧ 0 < α z
        · have := h.extra hbig.1 hbig.2 hpath
          omega
        · by_cases hac : A ≤ C
          · have := ht' hac
            omega
          · omega
      · have := (h.positive z hz (Nat.pos_of_ne_zero he)).2
        have := h.fixedEnd (Nat.pos_of_ne_zero he) hpath
        omega
    obtain ⟨y,p,hp',hl⟩ := est h.strong (h.size hm hor) h.target
      (Nat.pos_of_ne_zero hzero) ht cond
    have := h.freeEnd hp hp'
    omega
  have hac : A ≤ C := by
    by_contra hn
    have := bound d le_rfl (fun hle => False.elim (hn hle))
    omega
  have := bound (d-C) (Nat.sub_le _ _) (fun _ => le_rfl)
  omega

include h in
/-- Two vertices suffice to control paths from every vertex with too few
parents in J. The choices depend on J, and may coincide. -/
theorem Region.two_roots (ht : Target G W r α d A) (hne : J.Nonempty) (sub : J ⊆ S)
    (out : ∀ w ∈ S, ∀ b ∈ J, G w b → w ∈ J ∨ w = y) :
    ∃ a ∈ J, ∃ b ∈ J, ∀ z ∈ J, (inNeighbors G J z).card < d-1 →
      (∀ p, Path G J z a p → p.length ≤ d) ∨ (∀ p, Path G J z b p → p.length ≤ d) := by
  obtain ⟨a, ha, da⟩ := h.strong.lastDeparture hne sub h.target
  obtain ⟨b, hb, db⟩ := ht.strong.lastDeparture hne (sub.trans h.sub) ht.root
  refine ⟨a, ha, b, hb, ?_⟩
  intro z hz hsmall
  by_cases he : cost z = 0
  · have := inDegree_loss G y out hz
    have := (h.zero z (sub hz) he).2
    have pos : 0 < α z := by omega
    right
    intro p hp
    obtain ⟨q,hq,hl⟩ := db hp
    have := ht.fixedEnd pos hq
    omega
  · left
    intro p hp
    obtain ⟨q,hq,hl⟩ := da hp
    have := h.fixedEnd (Nat.pos_of_ne_zero he) hq
    omega

end Jackson
