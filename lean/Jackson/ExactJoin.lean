import Jackson.ExactJoinLinks
import Jackson.Tour

/-! Lemma 14 of the 17 December manuscript. The cyclic order of the rows
is explicit, as is its expansion. An optional formal step can occur inside
one additional path. All links between rows are genuine arcs. -/

namespace Jackson

open Finset Joining Packing

variable {V : Type*} [DecidableEq V] {D F : V → V → Prop}
    {K H B I X S J : Finset V} {s f : V → V} {L : V → List V}
    {d E C : ℕ} {a b : V} {l r : List V}

namespace Joining

/-- p is the order of the paths. The expanded list contains each row as
a contiguous block, and both the row set and the vertex set are exact.
D supplies every link. F also allows the optional formal internal step. -/
structure Joined (D F : V → V → Prop) (S J : Finset V) (L : V → List V)
    (f : V → V) (p : List V) : Prop where
  links : Cycle (Steps D f) J p
  order : p.toFinset = J
  expanded : Cycle F S (p.flatMap L)
  cover : (p.flatMap L).toFinset = S

theorem Family.joined (h : Family F S J L f) (inc : ∀ ⦃x y⦄, D x y → F x y)
    (c : Span (Steps D f) J) : ∃ p, Joined D F S J L f p := by
  obtain ⟨p, ⟨x, y, hp, close⟩, eq⟩ := c
  have lift : Path (Steps F f) J x y p :=
    { hp with chain := hp.chain.imp (fun _ _ e => inc e) }
  have path := h.expand_path lift
  refine ⟨p, ⟨x, y, hp, close⟩, eq, ⟨_, _, path, inc close⟩, ?_⟩
  apply Subset.antisymm
  · exact fun _ hx => path.inside _ (List.mem_toFinset.mp hx)
  intro z hz
  obtain ⟨v, vi, zv⟩ := h.cover _ hz
  have vp : v ∈ p := List.mem_toFinset.mp (by rwa [eq])
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, vp, zv⟩)

private theorem Family.simple_matching (h : Family F S (I ∪ X) L f)
    (base : Base D K H B s)
    (simple : ∀ x ∈ I, Simple K H B x (f x) (L x))
    (real : ∀ x ∈ I, F x (f x) → D x (f x)) :
    SimpleMatching D K H B I f := by
  have sub : I ⊆ I ∪ X := subset_union_left
  refine ⟨?_, ?_, ?_, h.inj.mono sub⟩
  · intro x hx
    rcases simple _ hx with ⟨w, _⟩ | ⟨b, _⟩
    · exact (mem_sdiff.mp w).1
    exact base.paired b
  · intro x hx xb
    rcases simple _ hx with ⟨_, eq⟩ | ⟨b, _⟩
    · exact Eq.symm (by simpa [eq] using (h.paths x (sub hx)).last)
    exact (xb b).elim
  intro x hx xb
  rcases simple _ hx with ⟨w, _⟩ | ⟨_, a, eq⟩
  · exact ((mem_sdiff.mp w).2 xb).elim
  have chain := (h.paths x (sub hx)).chain
  rw [eq] at chain
  exact ⟨a, real _ hx (List.isChain_cons_cons.mp chain).1⟩

/-- Allow an internal step from a to b whether or not that arc exists. -/
def formalStep (D : V → V → Prop) (a b x y : V) := D x y ∨ x = a ∧ y = b

omit [DecidableEq V] in
theorem cut_formal (cyc : Cycle (formalStep D a b) S ((l ++ [a]) ++ b :: r)) :
    Path D S b a ((b :: r) ++ (l ++ [a])) := by
  obtain ⟨x, y, hp, close⟩ := cyc
  have pre := Circle.Tour.split_prefix hp
  have post := hp.suffix
  have sep := hp.nodup.disjoint
  have noA : a ∉ b :: r := fun ha => sep (by simp) ha
  have noB : b ∉ l ++ [a] := fun hb => sep hb (by simp)
  have left : Path D S x a (l ++ [a]) := by
    refine { pre with chain := ?_ }
    apply pre.chain.imp_of_mem_imp
    intro u v _ hv e
    exact e.resolve_right (fun step => noB (step.2 ▸ hv))
  have right : Path D S b y (b :: r) := by
    refine { post with chain := ?_ }
    apply post.chain.imp_of_mem_imp
    intro u v hu _ e
    exact e.resolve_right (fun step => noA (step.1 ▸ hu))
  have edge : D y x := close.resolve_right (fun step => noA (step.1 ▸ post.end_mem))
  exact right.append left edge sep.symm

end Joining

namespace DegreeGroups

/-- Lemma 14. S is the union of the disjoint paths. I indexes the selected
singletons and arcs, X the additional paths of unrestricted order. -/
theorem join (h : DegreeGroups D K H B s d E) (ho : Oriented D)
    (family : Family D S (I ∪ X) L f) (dis : Disjoint I X)
    (simple : ∀ x ∈ I, Simple K H B x (f x) (L x))
    (bounds : AdmissibleLinks D H B I X f E C) :
    ∃ p, Joined D D S (I ∪ X) L f p := by
  have rows := family.simple_matching h.base simple (fun _ _ e => e)
  exact family.joined (fun _ _ e => e) (h.link_cycle ho rows dis bounds)

/-- Lemma 14 with a formal step in an additional path. The path after
the cut uses only real arcs, starts at b, ends at a, and covers S exactly. -/
theorem join_cut (h : DegreeGroups D K H B s d E) (ho : Oriented D)
    (family : Family (formalStep D a b) S (I ∪ X) L f) (dis : Disjoint I X)
    (simple : ∀ x ∈ I, Simple K H B x (f x) (L x))
    (bounds : AdmissibleLinks D H B I X f E C)
    (step : ∃ x ∈ X, ∃ l r, L x = l ++ a :: b :: r) :
    ∃ p l r, Joined D (formalStep D a b) S (I ∪ X) L f p ∧
      p.flatMap L = (l ++ [a]) ++ b :: r ∧
      Path D S b a ((b :: r) ++ (l ++ [a])) ∧
      ((b :: r) ++ (l ++ [a])).toFinset = S := by
  obtain ⟨x, hx, l, r, split⟩ := step
  have xj : x ∈ I ∪ X := mem_union_right _ hx
  have ax : a ∈ L x := by simp [split]
  have rows : SimpleMatching D K H B I f := by
    apply family.simple_matching h.base simple
    intro y hy edge
    have yj : y ∈ I ∪ X := mem_union_left _ hy
    have ne : y ≠ x := fun eq => disjoint_left.mp dis hy (eq.symm ▸ hx)
    apply edge.resolve_right
    intro fake
    exact family.separate _ yj _ xj ne (family.paths _ yj).start_mem (fake.1.symm ▸ ax)
  obtain ⟨p, joined⟩ := family.joined (fun _ _ e => Or.inl e) (h.link_cycle ho rows dis bounds)
  have xp : x ∈ p := List.mem_toFinset.mp (by rwa [joined.order])
  obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp xp
  let left := u.flatMap L ++ l
  let right := r ++ v.flatMap L
  have expanded : (u ++ x :: v).flatMap L = (left ++ [a]) ++ b :: right := by
    simp [left, right, split, List.append_assoc]
  have cyc := joined.expanded
  have full := joined.cover
  rw [expanded] at cyc full
  exact ⟨_, left, right, joined, expanded, cut_formal cyc,
    by rwa [List.toFinset_append, union_comm, ← List.toFinset_append]⟩

end DegreeGroups
end Jackson
