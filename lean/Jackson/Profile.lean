import Jackson.Successors
import Jackson.Finish

/-! The two alternatives of Definition 13 with a common error E.
Bounds on the outdegrees in W follow by subtracting the number of pairs
from the floor. All inequalities are integral. -/

namespace Jackson

/-- For a singleton, only its internal outdegree is required. Adding
the number of pairs converts that test to the common scale k. -/
noncomputable def capacity {V : Type*} [DecidableEq V] (D : V → V → Prop)
    (H B : Finset V) (x : V) : ℕ :=
  if x ∈ H then (outNeighbors D (H \ B) x).card + B.card
  else (outNeighbors D H x).card

open Finset in
theorem capacity_ge {V : Type*} [DecidableEq V] (D : V → V → Prop)
    (H B : Finset V) (x : V) :
    (outNeighbors D H x).card ≤ capacity D H B x := by
    have sub : outNeighbors D H x ⊆ outNeighbors D (H \ B) x ∪ B := by
      intro z hz
      obtain ⟨zh, e⟩ := mem_outNeighbors.mp hz
      by_cases zb : z ∈ B
      · exact mem_union_right _ zb
      exact mem_union_left _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨zh, zb⟩, e⟩)
    unfold capacity
    split
    · exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    exact le_rfl

structure GroupProfile {V : Type*} [DecidableEq V] (D : V → V → Prop)
    (K H B : Finset V) (s : V → V) (k E : ℕ) : Prop where
  base : Packing.Base D K H B s
  cap : K.card ≤ 2*k
  size : 2*k ≤ K.card + E
  floor : ∀ a ∈ K \ B, k ≤ capacity D H B a + E
  kind : (H = B ∧ (∀ b ∈ B, B.card ≤ (inNeighbors D (K \ H) b).card + E) ∧
      10^15*(E+1) ≤ k) ∨
    (10^15*(E+1) ≤ (H \ B).card ∧
      (∀ b ∈ B, (H \ B).card ≤ (inNeighbors D (H \ B) b).card + E) ∧
      (∀ w ∈ H \ B, (H \ B).card ≤ 2*(inNeighbors D (H \ B) w).card + E))

end Jackson
