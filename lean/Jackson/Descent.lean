import Jackson.Departure
import Jackson.Access

/-!
# The cost of the last entry (§2.2)

The source added in the paper stays implicit. For each vertex, `cost` records
the score at the last outside sender, or zero when no sender has been used.
We keep both path tests for every positive cost. They are preserved by a
single extension, so minimality can be taken over these local inequalities.
-/
namespace Jackson

variable {V : Type*} {G : V → V → Prop} {W S T : Finset V}
  {α cost : V → ℕ} {u r x : V} {d A C : ℕ}

/-- The output of Proposition 6, with path maxima stated universally. -/
structure Target (G : V → V → Prop) (W : Finset V) (r : V) (α : V → ℕ) (d A : ℕ) : Prop where
  orient : Oriented G
  strong : Strong G W
  size : 2 ≤ W.card
  root : r ∈ W
  pos : 0 < A
  max : ∀ x ∈ W, α x ≤ A
  attains : ∃ x ∈ W, α x = A
  degree : ∀ x ∈ W, d ≤ (inNeighbors G W x).card + α x
  fixedEnd : ∀ ⦃x p⦄, 0 < α x → Path G W x r p → α x + p.length ≤ d
  freeEnd : ∀ ⦃x y p⦄, α x = A → Path G W x y p → A + p.length < 2*d

/-- Zero cost means the original charge still covers every missing parent.
A positive cost pays for the degree and can be prefixed to either path test. -/
structure Region (G : V → V → Prop) (W : Finset V) (α : V → ℕ) (d A C : ℕ)
    (S : Finset V) (u : V) (cost : V → ℕ) : Prop where
  sub : S ⊆ W
  strong : Strong G S
  target : u ∈ S
  paid : ∃ x ∈ S, 0 < cost x
  zero : ∀ x ∈ S, cost x = 0 → α x < A ∧ d ≤ (inNeighbors G S x).card + α x
  positive : ∀ x ∈ S, 0 < cost x → A ≤ cost x ∧ d ≤ (inNeighbors G S x).card + cost x
  fixedEnd : ∀ ⦃x p⦄, 0 < cost x → Path G S x u p → cost x + p.length ≤ d
  freeEnd : ∀ ⦃x y p⦄, 0 < cost x → Path G S x y p → cost x + p.length < 2*d
  extra : C < A → ∀ ⦃x p⦄, 0 < α x → Path G S x u p → α x + p.length ≤ d

def Minimal (G : V → V → Prop) (W : Finset V) (α : V → ℕ) (d A C : ℕ) (S : Finset V) :=
  ∀ ⦃T v c⦄, Region G W α d A C T v c → S.card ≤ T.card

theorem Target.minimal (h : Target G W r α d A) (C : ℕ) :
    ∃ S u cost, Region G W α d A C S u cost ∧ Minimal G W α d A C S := by
  classical
  let c := fun x => if α x = A then A else 0
  have hc : ∀ x, 0 < c x → α x = A ∧ c x = A := by
    intro x
    simp only [c]
    split <;> simp_all only [lt_self_iff_false, false_implies, and_self, implies_true]
  have init : Region G W α d A C W r c := by
    refine ⟨Finset.Subset.refl _, h.strong, h.root, ?_, ?_, ?_, ?_, ?_, fun _ => h.fixedEnd⟩
    · obtain ⟨x, hx, he⟩ := h.attains
      exact ⟨x, hx, by simpa [c, he] using h.pos⟩
    · intro x hx hz
      refine ⟨lt_of_le_of_ne (h.max x hx) ?_, h.degree x hx⟩
      intro he
      simp [c, he, h.pos.ne'] at hz
    · intro x hx hp
      obtain ⟨he, he'⟩ := hc x hp
      rw [he', ← he]
      exact ⟨by omega, h.degree x hx⟩
    · intro x p hp hpath
      obtain ⟨he, he'⟩ := hc x hp
      rw [he', ← he]
      exact h.fixedEnd (he.symm ▸ h.pos) hpath
    · intro x y p hp hpath
      rw [(hc x hp).2]
      exact h.freeEnd (hc x hp).1 hpath
  have hex : ∃ n : ℕ, ∃ S u c, Region G W α d A C S u c ∧ S.card = n :=
    ⟨_, W, r, c, init, rfl⟩
  obtain ⟨S, u, b, hr, he⟩ := Nat.find_spec hex
  refine ⟨S, u, b, hr, ?_⟩
  intro T v a ht
  rw [he]
  exact Nat.find_min' hex ⟨T, v, a, ht, rfl⟩

theorem Region.exists_max (h : Region G W α d A C S u cost) :
    ∃ x ∈ S, 0 < cost x ∧ ∀ z ∈ S, cost z ≤ cost x := by
  obtain ⟨v,hv,hp⟩ := h.paid
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image S cost ⟨v,hv⟩
  exact ⟨x,hx,hp.trans_le (hm v hv),hm⟩

theorem inDegree_loss (G : V → V → Prop) (x : V)
    (outside : ∀ a ∈ S, ∀ b ∈ T, G a b → a ∈ T ∨ a = x)
    {z : V} (hz : z ∈ T) :
    (inNeighbors G S z).card ≤ (inNeighbors G T z).card + 1 := by
  classical
  apply le_trans _ (Finset.card_insert_le x (inNeighbors G T z))
  apply Finset.card_le_card
  intro a ha
  obtain ⟨has, e⟩ := mem_inNeighbors.mp ha
  rcases outside a has z hz e with ht | rfl
  · exact Finset.mem_insert_of_mem (mem_inNeighbors.mpr ⟨ht,e⟩)
  · exact Finset.mem_insert_self _ _

theorem Region.degree (h : Region G W α d A C S u cost)
    (hx : x ∈ S) (hp : 0 < cost x) (hm : ∀ v ∈ S, cost v ≤ cost x) :
    ∀ z ∈ S, d ≤ (inNeighbors G S z).card + cost x := by
  intro z hz
  have hA := (h.positive x hx hp).1
  by_cases he : cost z = 0
  · obtain ⟨_, _⟩ := h.zero z hz he
    omega
  · have := (h.positive z hz (Nat.pos_of_ne_zero he)).2
    exact this.trans (Nat.add_le_add_left (hm z hz) _)

/-- If a maximally costly entry differs from the target, delete it.
The new source among the target's ancestors loses at most this one parent.
A last departure is used for both tests with a prescribed end. -/
theorem Region.only_max (h : Region G W α d A C S u cost)
    (hmin : Minimal G W α d A C S) (hx : x ∈ S) (hp : 0 < cost x)
    (hm : ∀ v ∈ S, cost v ≤ cost x) : x = u := by
  classical
  by_contra hxu
  have hu : u ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxu, h.target⟩
  obtain ⟨T, ⟨a, ha⟩, hsub, hs, closed, reach⟩ := exists_source_to G hu
  have sub : T ⊆ S := hsub.trans (Finset.erase_subset _ _)
  have miss : x ∉ T := fun ht => (Finset.mem_erase.mp (hsub ht)).1 rfl
  have outside : ∀ w ∈ S, ∀ b ∈ T, G w b → w ∈ T ∨ w = x := by
    intro w hw b hb e
    by_cases he : w = x
    · exact .inr he
    · exact .inl (closed w (Finset.mem_erase.mpr ⟨he,hw⟩) b hb e)
  obtain ⟨l, hl⟩ := reach a ha
  obtain ⟨v, hv, depart⟩ := hl.lastDeparture ha hsub
  let c := fun z => if G x z then cost x + 1 else cost z
  have keep : ∀ z ∈ T, ¬ G x z → (inNeighbors G S z).card ≤ (inNeighbors G T z).card := by
    intro z hz hn
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hw, e⟩ := mem_inNeighbors.mp hw
    exact mem_inNeighbors.mpr ⟨(outside w hw z hz e).resolve_right
      (fun he => hn (he ▸ e)), e⟩
  have hnew : Region G W α d A C T v c := by
    refine ⟨sub.trans h.sub, hs, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := h.strong x hx a (sub ha)
      by_contra hno
      have avoid : ∀ w ∈ q, w ∉ T := by
        apply hq.propagate (fun w => w ∉ T) miss
        intro w hw z _ e _ hwt hzt
        have eq := (outside w hw z hzt e).resolve_left hwt
        subst w
        exact hno ⟨z, hzt, by simp [c, e]⟩
      exact avoid a hq.end_mem ha
    · intro z hz he
      by_cases e : G x z
      · simp [c,e] at he
      · simp only [c, ite_eq_right e] at he
        obtain ⟨hlt, hd⟩ := h.zero z (sub hz) he
        exact ⟨hlt, hd.trans (Nat.add_le_add_right (keep z hz e) _)⟩
    · intro z hz hpz
      by_cases e : G x z
      · simp only [c, ite_eq_left e]
        have := (h.positive x hx hp).1
        have := h.degree hx hp hm z (sub hz)
        have := inDegree_loss G x outside hz
        omega
      · simp only [c, ite_eq_right e] at hpz ⊢
        obtain ⟨hle, hd⟩ := h.positive z (sub hz) hpz
        exact ⟨hle, hd.trans (Nat.add_le_add_right (keep z hz e) _)⟩
    · intro z p hpos hpath
      obtain ⟨q,hq,hlen⟩ := depart hpath
      by_cases e : G x z
      · have fresh : x ∉ q := fun hm' => Finset.notMem_erase _ _ (hq.inside _ hm')
        have hb := h.fixedEnd hp ((hq.mono (Finset.erase_subset _ _)).cons hx e fresh)
        simp only [c, ite_eq_left e, List.length_cons] at hb ⊢
        omega
      · simp only [c, ite_eq_right e] at hpos ⊢
        exact (Nat.add_le_add_left hlen _).trans
          (h.fixedEnd hpos (hq.mono (Finset.erase_subset _ _)))
    · intro z w p hpos hpath
      by_cases e : G x z
      · have fresh : x ∉ p := fun hm' => miss (hpath.inside _ hm')
        have hb := h.freeEnd hp ((hpath.mono sub).cons hx e fresh)
        simp only [c, ite_eq_left e, List.length_cons] at hb ⊢
        omega
      · simp only [c, ite_eq_right e] at hpos ⊢
        exact h.freeEnd hpos (hpath.mono sub)
    · intro hC z p hpos hpath
      obtain ⟨q,hq,hlen⟩ := depart hpath
      exact (Nat.add_le_add_left hlen _).trans
        (h.extra hC hpos (hq.mono (Finset.erase_subset _ _)))
  exact (Finset.card_erase_lt_of_mem hx).not_ge ((hmin hnew).trans (Finset.card_le_card hsub))

end Jackson
