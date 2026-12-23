import Jackson.Minimum

/-! Connect the minimum to the two uses of path deletion. -/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S A Z : Finset V}
  {x y z : V} {p q : List V} {a b d : ℕ} {α β : V → ℕ} {P : Frame}

theorem Charged.select (H : Charged G S α β d) (ho : Oriented G)
    (ha : 0 < a) (hb : 0 < b) (hi : ∀ x ∈ S, α x ≤ a) (hout : ∀ x ∈ S, β x ≤ b)
    (hp : Path G S x y p) (hx : α x = a) (hy : β y = b)
    (hmax : ∀ ⦃u v r⦄, Path G S u v r → α u = a → β v = b →
      (∀ z ∈ p, z ∈ r) → r.length ≤ p.length) :
    ∃ (F : Frame) (D : Deletion G S F), D.p = p ∧ D.α = α ∧ D.β = β ∧
      F.a = a ∧ F.b = b ∧ F.N = 2*d := by
  have ht := H.test hp (by omega) (by omega)
  let F : Frame := ⟨p.length, a, b, p.length + a + b - 1, 2*d, hp.positive, ha, hb,
    by omega, by omega⟩
  let D : Deletion G S F :=
    ⟨α, β, x, y, p, hp, rfl, ho, hx, hy, hi, hout, H.cycle, H.test, hmax⟩
  exact ⟨F, D, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace Deletion

variable [DecidableEq V] (D : Deletion G S P)

theorem smaller : D.remainder.card < S.card := by
  apply card_lt_card
  exact ⟨D.sub, fun h => (D.mem_remainder.mp (h D.path.start_in)).2 D.path.start_mem⟩

theorem charged (H : Charged G S D.α D.β d) (hn : P.N = 2*d) :
    Charged G D.remainder D.increasedA D.increasedB d := by
  constructor
  · intro x hx
    obtain ⟨a, p, ha, hp⟩ := H.starts x (D.sub hx)
    exact D.restart hp ha hx
  · intro x hx
    obtain ⟨b, p, hb, hp⟩ := H.stops x (D.sub hx)
    exact D.stop_early hp hx hb
  · exact fun _ hc => H.cycle (cycle_mono D.sub hc)
  · intro x y p hp hx hy
    rw [← hn]
    exact D.increased_test hp hx hy
  · intro x hx
    rw [D.indegree]
    exact H.indegree x (D.sub hx)
  · intro x hx hsmall
    rw [D.outdegree]
    exact H.outdegree x (D.sub hx) (by unfold increasedB at hsmall; omega)

/-- An isolated nonempty part of the remainder has contacts in each direction. -/
theorem contacts (hs : Strong G S) (hx : x ∈ A) (sub : A ⊆ D.remainder)
    (out : Closed G D.remainder A) (inn : Closed (flip G) D.remainder A) :
    (∃ w ∈ D.p, ∃ z ∈ A, G w z) ∧ (∃ w ∈ D.p, ∃ z ∈ A, G z w) := by
  have hu : D.u ∉ A := fun h => (D.mem_remainder.mp (sub h)).2 D.path.start_mem
  have hx' := D.sub (sub hx)
  constructor
  · by_contra hn
    have hc : Closed (flip G) S A := by
      intro z hz w hw e
      by_cases h : w ∈ D.p
      · exact False.elim (hn ⟨w, h, z, hz, e⟩)
      · exact inn z hz w (D.mem_remainder.mpr ⟨hw, h⟩) e
    obtain ⟨p, hp⟩ := hs D.u D.path.start_in x hx'
    exact hu (hc.along hp.reverse hx _ hp.reverse.end_mem)
  · by_contra hn
    have hc : Closed G S A := by
      intro z hz w hw e
      by_cases h : w ∈ D.p
      · exact False.elim (hn ⟨w, h, z, hz, e⟩)
      · exact out z hz w (D.mem_remainder.mpr ⟨hw, h⟩) e
    obtain ⟨p, hp⟩ := hs x hx' D.u D.path.start_in
    exact hu (hc.along hp hx _ hp.end_mem)

theorem part (H : Charged G S D.α D.β d) (hn : P.N = 2*d)
    (hm : Minimum G d S.card) (hd : 0 < d) (hs : Strong G S)
    (sub : Z ⊆ D.remainder) (closed : Closed G D.remainder Z)
    (hfull : ∀ x ∈ Z, d ≤ (outNeighbors G S x).card + D.β x) (hx : x ∈ Z) :
    ∃ A k, x ∈ A ∧ RegularContacts D A k := by
  have hfull' (x) (hx : x ∈ Z) :
      d ≤ (outNeighbors G D.remainder x).card + D.increasedB x := by
    rw [D.outdegree]
    exact hfull x hx
  obtain ⟨A, k, hxA, subA, out, inn, reg⟩ :=
    hm.closed D.orient hd (D.charged H hn) D.smaller.le sub
      (lt_of_le_of_lt (card_le_card sub) D.smaller) closed hfull' hx
  obtain ⟨enter, leave⟩ := D.contacts hs hxA subA out inn
  have := reg.positive
  exact ⟨A, d - k, hxA, subA, reg.tour D.orient, by omega,
    by rw [reg.size]; omega, reg.initial, reg.terminal, enter, leave⟩

end Deletion

end Jackson.Circle
