import Jackson.ExactTargetOpening
import Jackson.ExactTargetComponents

/-! Section 3 of the 17 December manuscript. The order w is minimized
over all oriented graphs and both classes, on vertex types in any fixed
universe. Restricting this bound to one ambient relation lets us apply
the ancestor and exchange arguments of the original formalization. -/

namespace Jackson.Circle

open Finset
open scoped Classical

universe u

variable {V : Type u} {G : V → V → Prop} {S A Z : Finset V}
  {α β : V → ℕ} {x v : V} {d w : ℕ}

/-- Deleting any host vertex, then taking any weak component, gives
the stated first class with unit charges for precisely the lost arcs. -/
theorem initial_component [DecidableEq V] (ho : Oriented G) (hs : Strong G S) (hv : v ∈ S)
    (hi : ∀ x ∈ S, d ≤ (inNeighbors G S x).card)
    (hout : ∀ x ∈ S, d ≤ (outNeighbors G S x).card)
    (hc : ∀ ⦃p⦄, Cycle G S p → p.length ≤ 2*d)
    (part : WeakComponent G (S.erase v) A) :
    let a : V → ℕ := fun x => if G v x then 1 else 0
    let b : V → ℕ := fun x => if G x v then 1 else 0
    Charged G A a b d ∧ WeakFirst G A a b d := by
  intro a b
  let T := S.erase v
  have sub : T ⊆ S := erase_subset _ _
  have full : Full G T b d :=
    fun x hx => (hout x (sub hx)).trans (single_loss (flip G) S v x)
  have req : Charged G T a b d := by
    constructor
    · intro x hx
      obtain ⟨p, hp⟩ := hs v hv x (sub hx)
      obtain ⟨y, q, hy, hq⟩ := after_start hp (mem_erase.mp hx).1
      exact ⟨y, q, by simp [a, hy], hq⟩
    · intro x hx
      obtain ⟨p, hp⟩ := hs x (sub hx) v hv
      obtain ⟨y, q, hy, hq⟩ := after_start hp.reverse (mem_erase.mp hx).1
      change G y v at hy
      exact ⟨y, _, by simp [b, hy], hq.reverse⟩
    · exact fun _ h => hc (cycle_mono sub h)
    · intro x y p hp hx hy
      have ex : G v x := by by_contra hn; simp [a, hn] at hx
      have ey : G y v := by by_contra hn; simp [b, hn] at hy
      have hn : v ∉ p := fun h => notMem_erase _ _ (hp.inside v h)
      have := hc ⟨_, _, (hp.mono sub).cons hv ex hn, ey⟩
      simp only [List.length_cons] at this
      simp only [a, b, ite_eq_left ex, ite_eq_left ey]
      omega
    · exact fun x hx => (hi x (sub hx)).trans (single_loss G S v x)
    · exact fun x hx _ => full x hx
  refine ⟨req.component part, part.weak, full.component part, ?_⟩
  rintro ⟨k, reg⟩
  obtain ⟨x, hx⟩ := part.weak.1
  have pos := reg.positive
  have head := reg.initial _ hx
  have tail := reg.terminal _ hx
  by_cases edge : G v x
  · simp [b, ho edge] at tail
    omega
  simp [a, edge] at head
  omega

/-- Attainment of a specified order in one of the two classes. -/
def ClassOrder (d w : ℕ) : Prop :=
  ∃ (V : Type u) (G : V → V → Prop) (S : Finset V) (α β : V → ℕ),
    Oriented G ∧ Charged G S α β d ∧
    (WeakFirst G S α β d ∨ ∃ v, Second G S α β d v) ∧ S.card = w

structure TwoClassMinimum (d w : ℕ) : Prop where
  attained : ClassOrder.{u} d w
  least : ∀ n, ClassOrder.{u} d n → w ≤ n

theorem two_class_minimum (ho : Oriented G) (hs : Strong G S) (hne : S.Nonempty)
    (hd : 0 < d) (hi : ∀ x ∈ S, d ≤ (inNeighbors G S x).card)
    (hout : ∀ x ∈ S, d ≤ (outNeighbors G S x).card)
    (hc : ∀ ⦃p⦄, Cycle G S p → p.length ≤ 2*d) :
    ∃ w, TwoClassMinimum.{u} d w := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨z, hz⟩ := card_pos.mp (hd.trans_le (hout v hv))
  obtain ⟨hz, e⟩ := mem_outNeighbors.mp hz
  have hzt : z ∈ S.erase v := mem_erase.mpr ⟨fun h => ho e (h ▸ e), hz⟩
  obtain ⟨A, _, part⟩ := weak_component_at G hzt
  obtain ⟨req, first⟩ := initial_component ho hs hv hi hout hc part
  have ex : ∃ n, ClassOrder.{u} d n := ⟨_, V, G, A, _, _, ho, req, .inl first, rfl⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩

namespace TwoClassMinimum

theorem restrict (m : TwoClassMinimum.{u} d w) (ho : Oriented G) : Minimum G d w := by
  apply classBound_iff.mp
  intro S α β req cls
  exact m.least _ ⟨V, G, S, α, β, ho, req, cls, rfl⟩

/-- Lemma 7, first assertion. The score hypothesis ranges over all starts. -/
theorem ancestors_bound (m : TwoClassMinimum.{u} d w) (ho : Oriented G) (hd : 0 < d)
    (req : Charged G S α β d) (hv : v ∈ S)
    (low : ∀ ⦃x p⦄, Path G S x v p → 0 < α x → α x + p.length ≤ d) :
    w ≤ (ancestors G S v).card :=
  (m.restrict ho).ancestors_bound hd req hv low

/-- Lemma 7, second assertion. The set has no exterior parent and each
of its weak components is regular for the original charges. -/
theorem closed (m : TwoClassMinimum.{u} d w) (ho : Oriented G) (hd : 0 < d)
    (req : Charged G S α β d) (size : S.card ≤ w) (sub : Z ⊆ S) (small : Z.card < w)
    (cl : Closed G S Z) (full : ∀ x ∈ Z, d ≤ (outNeighbors G S x).card + β x) :
    Closed (flip G) S Z ∧ ∀ A, WeakComponent G Z A → ∃ k, Regular G A α β d k := by
  have cover : ∀ x ∈ Z, ∃ T k, x ∈ T ∧ T ⊆ Z ∧ Closed G S T ∧
      Closed (flip G) S T ∧ Regular G T α β d k := by
    intro x hx
    obtain ⟨T, k, xt, ts, out, inc, reg⟩ :=
      (m.restrict ho).closed ho hd req size sub small cl full hx
    refine ⟨T, k, xt, ?_, out, inc, reg⟩
    intro y hy
    obtain ⟨p, hp⟩ := reg.strong ho x xt y hy
    exact cl.along (hp.mono ts) hx _ hp.end_mem
  constructor
  · intro x hx y hy edge
    obtain ⟨T, _, xt, tz, _, inc, _⟩ := cover x hx
    exact tz (inc x xt y hy edge)
  intro A part
  obtain ⟨x, hx⟩ := part.weak.1
  obtain ⟨T, k, xt, tz, out, inc, reg⟩ := cover x (part.sub hx)
  have at' := part.weak.sub_of_meet (part.sub.trans sub) out inc hx xt
  have ta : T ⊆ A := by
    intro y hy
    obtain ⟨p, hp⟩ := reg.strong ho x xt y hy
    exact part.out.along (hp.mono tz) hx _ hp.end_mem
  exact ⟨k, (Subset.antisymm ta at') ▸ reg⟩

/-- Lemma 10, excluding the weakly connected full nonregular class. -/
theorem first_impossible (m : TwoClassMinimum.{u} d w) (ho : Oriented G) (hd : 0 < d)
    (req : Charged G S α β d) (size : S.card = w) (first : WeakFirst G S α β d) :
    False := by
  subst w
  exact first.first.impossible (m.restrict ho) req ho hd

/-- The selected graph itself gives the full conclusion of Proposition 6,
including the bound on paths with unrestricted last vertex. -/
theorem target (m : TwoClassMinimum.{u} d w) (hd : 0 < d) :
    ∃ (V : Type u) (G : V → V → Prop) (S : Finset V) (v : V) (α : V → ℕ) (a : ℕ),
      S.card = w ∧ Oriented G ∧ Target G S v α d a := by
  obtain ⟨V, G, S, α, β, ho, req, cls, size⟩ := m.attained
  rcases cls with first | ⟨v, second⟩
  · exact (m.first_impossible ho hd req size first).elim
  subst w
  obtain ⟨a, h⟩ := second.target req (m.restrict ho) ho hd
  exact ⟨V, G, S, v, α, a, rfl, ho, h⟩

end TwoClassMinimum
end Jackson.Circle
