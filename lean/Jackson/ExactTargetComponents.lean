import Jackson.Exchange

/-! Section 3.1. The two classes in the manuscript use ordinary weak
components. This file connects them to the minimum used in the reduction
and records the equality examples. -/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S T A Z : Finset V}
  {α β : V → ℕ} {x y : V} {d k w : ℕ}

def WeakEdge (G : V → V → Prop) (x y : V) := G x y ∨ G y x

def Weak (G : V → V → Prop) (S : Finset V) := S.Nonempty ∧ Strong (WeakEdge G) S

structure WeakComponent (G : V → V → Prop) (S A : Finset V) : Prop where
  sub : A ⊆ S
  weak : Weak G A
  out : Closed G S A
  inc : Closed (flip G) S A

theorem weak_component_at (G : V → V → Prop) (hx : x ∈ S) :
    ∃ A, x ∈ A ∧ WeakComponent G S A := by
  obtain ⟨A, ⟨a, ha⟩, sub, strong, src, reach⟩ := exists_source_to (WeakEdge G) hx
  have closed : Closed (WeakEdge G) S A := fun u hu v hv e => src v hv u hu e.symm
  obtain ⟨p, hp⟩ := reach a ha
  exact ⟨A, closed.along hp ha _ hp.end_mem, sub, ⟨⟨a, ha⟩, strong⟩,
    fun u hu v hv e => closed u hu v hv (.inl e),
    fun u hu v hv e => closed u hu v hv (.inr e)⟩

theorem Weak.sub_of_meet (h : Weak G A) (sub : A ⊆ S)
    (out : Closed G S T) (inc : Closed (flip G) S T) (ha : x ∈ A) (ht : x ∈ T) :
    A ⊆ T := by
  have closed : Closed (WeakEdge G) S T := by
    intro u hu v hv e
    exact e.elim (out u hu v hv) (inc u hu v hv)
  intro z hz
  obtain ⟨p, hp⟩ := h.2 x ha z hz
  exact closed.along (hp.mono sub) ht _ hp.end_mem

theorem Charged.component (h : Charged G S α β d) (part : WeakComponent G S A) :
    Charged G A α β d := by
  constructor
  · intro x hx
    obtain ⟨a, p, pos, hp⟩ := h.starts x (part.sub hx)
    refine ⟨a, p, pos, { hp with inside := ?_ }⟩
    exact fun u hu => part.inc.along hp.reverse hx u (List.mem_reverse.mpr hu)
  · intro x hx
    obtain ⟨b, p, pos, hp⟩ := h.stops x (part.sub hx)
    exact ⟨b, p, pos, part.out.keep hp hx⟩
  · exact fun _ hc => h.cycle (cycle_mono part.sub hc)
  · exact fun _ _ _ hp => h.test (hp.mono part.sub)
  · intro x hx
    exact (h.indegree _ (part.sub hx)).trans (Nat.add_le_add_right (part.inc.out_le hx) _)
  · intro x hx low
    exact (h.outdegree _ (part.sub hx) low).trans (Nat.add_le_add_right (part.out.out_le hx) _)

theorem Full.component (h : Full G S β d) (part : WeakComponent G S A) :
    Full G A β d :=
  fun _ hx => (h _ (part.sub hx)).trans (Nat.add_le_add_right (part.out.out_le hx) _)

/-- Equality of the two arc counts across every cut of a regular tournament. -/
theorem Regular.balanced_cut [DecidableEq V] (h : Regular G S α β d k) (sub : A ⊆ S) :
    ∑ x ∈ A, (outNeighbors G (S \ A) x).card =
      ∑ x ∈ A, (inNeighbors G (S \ A) x).card := by
  classical
  have degree (R : V → V → Prop) (x : V) :
      (outNeighbors R (S \ A) x).card + (outNeighbors R A x).card =
        (outNeighbors R S x).card := by
    have eq : outNeighbors R (S \ A) x = outNeighbors R S x \ outNeighbors R A x := by
      ext z
      simp only [mem_sdiff, mem_outNeighbors]
      tauto
    rw [eq, card_sdiff_add_card_eq_card]
    exact fun z hz => mem_outNeighbors.mpr
      ⟨sub (mem_outNeighbors.mp hz).1, (mem_outNeighbors.mp hz).2⟩
  have internal : ∑ x ∈ A, (outNeighbors G A x).card = ∑ x ∈ A, (inNeighbors G A x).card := by
    simp only [inNeighbors, outNeighbors, flip, card_eq_sum_ones, sum_filter]
    exact sum_comm
  apply Nat.add_right_cancel (m := ∑ x ∈ A, (outNeighbors G A x).card)
  conv_rhs => rw [internal]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  exact (degree G x).trans ((h.outdegree _ (sub hx)).trans
    ((h.indegree _ (sub hx)).symm.trans (degree (flip G) x).symm))

theorem Regular.strong (h : Regular G S α β d k) (ho : Oriented G) : Strong G S := by
  intro x hx y hy
  obtain ⟨t, rfl⟩ := (h.tour ho).some.start_at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (t.spans hy)
  exact ⟨_, prefix_path t.path hi⟩

/-- Each opening attains equality in the test, including order one. -/
theorem Regular.equality (h : Regular G S α β d k) (ho : Oriented G) (hx : x ∈ S) :
    ∃ y p, Path G S x y p ∧ p.length = S.card ∧ α x + p.length + β y = 2*d + 1 := by
  obtain ⟨t, rfl⟩ := (h.tour ho).some.start_at hx
  have pos := h.positive
  exact ⟨_, _, t.path, t.len, by
    rw [h.initial _ hx, h.terminal _ t.path.end_in, t.len, h.size]
    omega⟩

theorem Regular.charged_full (h : Regular G S α β d k) :
    Charged G S α β d ∧ Full G S β d := by
  have pos := h.positive
  have size := h.size
  have full : Full G S β d := by
    intro x hx
    rw [h.outdegree _ hx, h.terminal _ hx]
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun x hx _ => full _ hx⟩, full⟩
  · intro x hx
    exact ⟨x, _, by rw [h.initial _ hx]; omega, .singleton hx⟩
  · intro x hx
    exact ⟨x, _, by rw [h.terminal _ hx]; omega, .singleton hx⟩
  · rintro p ⟨x, y, hp, _⟩
    have := hp.card_bound
    omega
  · intro x y p hp _ _
    have := hp.card_bound
    rw [h.initial _ hp.start_in, h.terminal _ hp.end_in]
    omega
  intro x hx
  rw [h.indegree _ hx, h.initial _ hx]
  omega

/-- The first class in §3.1, with weak connectivity required. -/
def WeakFirst (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d : ℕ) :=
  Weak G S ∧ Full G S β d ∧ ¬ ∃ k, Regular G S α β d k

theorem WeakFirst.first (h : WeakFirst G S α β d) : First G S α β d := by
  obtain ⟨weak, full, bad⟩ := h
  obtain ⟨x, hx⟩ := weak.1
  refine ⟨full, x, hx, ?_⟩
  rintro ⟨A, k, ha, sub, out, inc, reg⟩
  have eq := Subset.antisymm sub (weak.sub_of_meet Subset.rfl out inc hx ha)
  exact bad ⟨k, eq ▸ reg⟩

/-- Any witness for the broader first class lies in a genuine first-class
component. In particular the minimum order is unchanged. -/
theorem First.component (h : First G S α β d) (req : Charged G S α β d) :
    ∃ A, WeakComponent G S A ∧ Charged G A α β d ∧ WeakFirst G A α β d := by
  obtain ⟨full, x, hx, bad⟩ := h
  obtain ⟨A, ha, part⟩ := weak_component_at G hx
  refine ⟨A, part, req.component part, part.weak, full.component part, ?_⟩
  rintro ⟨k, reg⟩
  exact bad ⟨A, k, ha, part.sub, part.out, part.inc, reg⟩

/-- A lower bound on both classes as written in the manuscript. -/
def ClassBound (G : V → V → Prop) (d w : ℕ) :=
  ∀ ⦃S α β⦄, Charged G S α β d →
    (WeakFirst G S α β d ∨ ∃ v, Second G S α β d v) → w ≤ S.card

theorem classBound_iff : ClassBound G d w ↔ Minimum G d w := by
  constructor
  · rintro bound S α β ⟨req, first | second⟩
    · obtain ⟨A, part, reqA, firstA⟩ := first.component req
      exact (bound reqA (.inl firstA)).trans (card_le_card part.sub)
    exact bound req (.inr second)
  rintro bound S α β req (first | second)
  · exact bound ⟨req, .inl first.first⟩
  exact bound ⟨req, .inr second⟩

end Jackson.Circle
