import Jackson.Tour
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Regularity when all degree comparisons are tight. A longest path
produces a cycle longer than the common degree. Every vertex outside a
longest such cycle has neighbors of both kinds on it and can be inserted. -/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S : Finset V}
  {x y z : V} {p q : List V} {a b k d : ℕ}

theorem longest_of_bounded {W : Type*} (P : W → Prop) (f : W → ℕ) (n : ℕ)
    (hne : ∃ w, P w) (hb : ∀ w, P w → f w ≤ n) :
    ∃ w, P w ∧ ∀ v, P v → f v ≤ f w := by
  classical
  have hex : ∃ i : ℕ, ∃ w, P w ∧ n - f w = i := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨_, w, hw, rfl⟩
  obtain ⟨w, hw, he⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun v hv => ?_⟩
  have := Nat.find_min' hex ⟨v, hv, rfl⟩
  have := hb v hv
  omega

theorem degree_bound (ho : Oriented G) (hx : x ∈ S) :
    (inNeighbors G S x).card + (outNeighbors G S x).card + 1 ≤ S.card := by
  classical
  have hd : Disjoint (inNeighbors G S x) (outNeighbors G S x) :=
    disjoint_left.mpr fun _ hi hj => ho (mem_inNeighbors.mp hi).2 (mem_outNeighbors.mp hj).2
  have hsub : inNeighbors G S x ∪ outNeighbors G S x ⊆ S.erase x := by
    intro w hw
    rcases mem_union.mp hw with hin | hout
    · obtain ⟨hw, e⟩ := mem_inNeighbors.mp hin
      exact mem_erase.mpr ⟨fun h => ho e (h ▸ e), hw⟩
    · obtain ⟨hw, e⟩ := mem_outNeighbors.mp hout
      exact mem_erase.mpr ⟨fun h => ho e (h ▸ e), hw⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, card_erase_of_mem hx] at this
  have := card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
  omega

theorem constant_degrees (hne : S.Nonempty)
    (hi : ∀ x ∈ S, (inNeighbors G S x).card = a)
    (ho : ∀ x ∈ S, (outNeighbors G S x).card = b) : a = b := by
  classical
  have he : ∑ x ∈ S, (inNeighbors G S x).card = ∑ x ∈ S, (outNeighbors G S x).card := by
    simp only [inNeighbors, outNeighbors, card_filter]
    rw [sum_comm]
    rfl
  rw [sum_const_nat hi, sum_const_nat ho] at he
  exact Nat.eq_of_mul_eq_mul_left (card_pos.mpr hne) he

/-- A longest path ends in a cycle longer than the required outdegree. -/
theorem long_cycle (ho : Oriented G) (hne : S.Nonempty) (hk : 0 < k)
    (hdeg : ∀ x ∈ S, k ≤ (outNeighbors G S x).card) :
    ∃ p, Cycle G S p ∧ k < p.length := by
  classical
  have hpath : ∃ p, ∃ x y, Path G S x y p := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, x, x, .singleton hx⟩
  obtain ⟨p, ⟨x, y, hp⟩, hmax⟩ := longest_of_bounded _ List.length S.card hpath
    (by rintro _ ⟨_, _, h⟩; exact h.card_bound)
  have he : ∃ i : ℕ, ∃ h : i < p.length, G y p[i] ∧ i + k < p.length := by
    by_contra hn
    have hsub : outNeighbors G S y ⊆ (p.drop (p.length - k)).toFinset := by
      intro z hz
      obtain ⟨hz, e⟩ := mem_outNeighbors.mp hz
      have hm : z ∈ p := by
        by_contra hm
        have := hmax _ ⟨_, _, hp.snoc hz e hm⟩
        simp at this
        omega
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
      have hle : p.length - k ≤ i := by
        by_contra h
        exact hn ⟨i, hi, e, by omega⟩
      apply List.mem_toFinset.mpr
      refine List.mem_iff_getElem.mpr ⟨i - (p.length - k), by rw [List.length_drop]; omega, ?_⟩
      rw [List.getElem_drop]
      exact hp.nodup.getElem_inj_iff.mpr (by omega)
    have hy : y ∈ (p.drop (p.length - k)).toFinset := by
      have := hp.positive
      exact List.mem_toFinset.mpr (suffix_path hp (i := p.length - k) (by omega)).end_mem
    have hlt : outNeighbors G S y ⊂ (p.drop (p.length - k)).toFinset :=
      ⟨hsub, fun hs => ho (mem_outNeighbors.mp (hs hy)).2 (mem_outNeighbors.mp (hs hy)).2⟩
    have := card_lt_card hlt
    rw [List.toFinset_card_of_nodup (hp.nodup.sublist (List.drop_sublist _ _)),
      List.length_drop] at this
    have := hdeg y hp.end_in
    omega
  obtain ⟨i, hi, e, hlen⟩ := he
  exact ⟨_, ⟨_, _, suffix_path hp hi, e⟩, by rw [List.length_drop]; omega⟩

/-- Saturation at all vertices gives the tournament property. -/
theorem complete (ho : Oriented G) (hx : x ∈ S) (hz : z ∈ S) (hne : z ≠ x)
    (hs : (inNeighbors G S x).card + (outNeighbors G S x).card + 1 = S.card) :
    G x z ∨ G z x := by
  classical
  by_contra h
  have hi : inNeighbors G (S.erase z) x = inNeighbors G S x := by
    ext v
    simp only [mem_inNeighbors, mem_erase]
    exact ⟨fun hv => ⟨hv.1.2, hv.2⟩, fun hv => ⟨⟨fun e => h (.inr (e ▸ hv.2)), hv.1⟩, hv.2⟩⟩
  have hout : outNeighbors G (S.erase z) x = outNeighbors G S x := by
    ext v
    simp only [mem_outNeighbors, mem_erase]
    exact ⟨fun hv => ⟨hv.1.2, hv.2⟩, fun hv => ⟨⟨fun e => h (.inl (e ▸ hv.2)), hv.1⟩, hv.2⟩⟩
  have := degree_bound ho (show x ∈ S.erase z from mem_erase.mpr ⟨hne.symm, hx⟩)
  rw [hi, hout, card_erase_of_mem hz] at this
  omega

/-- Propagate the direction of edges to an exterior vertex until
the first opportunity to insert it. -/
theorem insert_vertex (hp : Path G S x y p) (e : G x z) (hz : z ∈ S) (fresh : z ∉ p)
    (adj : ∀ w ∈ p, G w z ∨ G z w) (hs : (inNeighbors G S z).card < p.length) :
    ∃ r, Path G S x y r ∧ p.length < r.length := by
  classical
  by_contra hn
  have hall (i : ℕ) (hi : i < p.length) : G p[i] z := by
    induction i with
    | zero =>
      have he := hp.first
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at he
      rwa [Option.some.inj he]
    | succ i ih =>
      rcases adj _ (List.getElem_mem hi) with edge | edge
      · exact edge
      · have hi' : i < p.length := by omega
        have hnew := spliced_path hp (Path.singleton hz) (by simpa using fresh)
          hi' hi (ih hi') edge (by omega)
        apply False.elim
        refine hn ⟨_, hnew, ?_⟩
        rw [List.length_append, List.length_append, List.length_drop,
          List.length_take_of_le hi', List.length_singleton]
        omega
  have sub : p.toFinset ⊆ inNeighbors G S z := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw)
    exact mem_inNeighbors.mpr ⟨hp.inside _ (List.getElem_mem hi), hall i hi⟩
  have := card_le_card sub
  rw [List.toFinset_card_of_nodup hp.nodup] at this
  omega

theorem regular_tour (ho : Oriented G) (hne : S.Nonempty) (hsize : S.card = 2 * k + 1)
    (hi : ∀ x ∈ S, (inNeighbors G S x).card = k)
    (hout : ∀ x ∈ S, (outNeighbors G S x).card = k) : Nonempty (Tour G S) := by
  classical
  by_cases hk : k = 0
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, x, [x], .singleton hx, by simp [hsize, hk], by omega⟩
  obtain ⟨l, hc, hl⟩ := long_cycle ho hne (Nat.pos_of_ne_zero hk)
    (fun x hx => (hout x hx).ge)
  obtain ⟨p, ⟨x, y, hp, e⟩, hmax⟩ := longest_of_bounded (Cycle G S) List.length S.card
    ⟨l, hc⟩ (by rintro _ ⟨_, _, h, _⟩; exact h.card_bound)
  have hlong := hl.trans_le (hmax _ hc)
  refine ⟨x, y, p, hp, ?_, fun _ => e⟩
  apply le_antisymm hp.card_bound
  rw [← List.toFinset_card_of_nodup hp.nodup]
  apply card_le_card
  intro z hz
  apply List.mem_toFinset.mpr
  by_contra fresh
  have hadj (w) (hw : w ∈ p) : G w z ∨ G z w := by
    have hw' := hp.inside w hw
    apply complete ho hw' hz (fun he => fresh (he.symm ▸ hw))
    rw [hi _ hw', hout _ hw']
    omega
  rcases hadj x hp.start_mem with ein | ex
  · obtain ⟨r, hr, hlt⟩ := insert_vertex hp ein hz fresh hadj (by rw [hi _ hz]; exact hlong)
    exact hlt.not_ge (hmax _ ⟨_, _, hr, e⟩)
  rcases hadj y hp.end_mem with ey | ey
  · have := hmax _ ⟨_, _, hp.snoc hz ey fresh, ex⟩
    rw [List.length_append, List.length_singleton] at this
    omega
  · have hs : (inNeighbors (flip G) S z).card < p.reverse.length := by
      change (outNeighbors G S z).card < _
      rw [hout z hz, List.length_reverse]
      exact hlong
    obtain ⟨r, hr, hlt⟩ := insert_vertex hp.reverse ey hz (by simpa using fresh)
      (fun w hw => (hadj w (List.mem_reverse.mp hw)).symm) hs
    have := hmax _ ⟨_, _, hr.reverse, e⟩
    rw [List.length_reverse] at this hlt
    omega

/-- A regular charged tournament, described by its degree and charge. -/
structure Regular (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d k : ℕ) : Prop where
  positive : k < d
  size : S.card = 2 * k + 1
  indegree : ∀ x ∈ S, (inNeighbors G S x).card = k
  outdegree : ∀ x ∈ S, (outNeighbors G S x).card = k
  initial : ∀ x ∈ S, α x = d - k
  terminal : ∀ x ∈ S, β x = d - k

variable {α β : V → ℕ}

theorem Regular.tour (h : Regular G S α β d k) (ho : Oriented G) : Nonempty (Tour G S) :=
  regular_tour ho (card_pos.mp (by rw [h.size]; omega)) h.size h.indegree h.outdegree

/-- The order bound forced by a spanning path between the maxima
forces equality in every degree and charge comparison. -/
theorem saturated (ho : Oriented G) (hne : S.Nonempty) (ha : 0 < a)
    (hsize : S.card + a + b ≤ 2 * d + 1)
    (hi : ∀ x ∈ S, d ≤ (inNeighbors G S x).card + α x)
    (hout : ∀ x ∈ S, d ≤ (outNeighbors G S x).card + β x)
    (hα : ∀ x ∈ S, α x ≤ a) (hβ : ∀ x ∈ S, β x ≤ b) :
    ∃ k, Regular G S α β d k := by
  have he (x) (hx : x ∈ S) :
      (inNeighbors G S x).card + a = d ∧ (outNeighbors G S x).card + b = d ∧
      α x = a ∧ β x = b ∧ S.card + a + b = 2 * d + 1 := by
    have := degree_bound ho hx
    have := hi x hx
    have := hout x hx
    have := hα x hx
    have := hβ x hx
    omega
  have hi' (x) (hx : x ∈ S) : (inNeighbors G S x).card = d - a := by
    have := he x hx
    omega
  have ho' (x) (hx : x ∈ S) : (outNeighbors G S x).card = d - b := by
    have := he x hx
    omega
  have := constant_degrees hne hi' ho'
  obtain ⟨x, hx⟩ := hne
  have := he x hx
  refine ⟨d - a, by omega, by omega, hi', ?_, ?_, ?_⟩
  · intro y hy
    have := ho' y hy
    omega
  · intro y hy
    have := he y hy
    omega
  · intro y hy
    have := he y hy
    omega

end Jackson.Circle
