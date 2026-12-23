import Jackson.Moves

/-! Definition 13 with a common integer error E. In the first case
the order of W must also be bounded below by a positive fraction
of d along the sequence. No uniform bound on missing arcs from
one singleton to B is assumed. -/
namespace Jackson

structure DegreeGroups {V : Type*} [DecidableEq V] (D : V → V → Prop)
    (K H B : Finset V) (s : V → V) (d E : ℕ) : Prop where
  base : Packing.Base D K H B s
  cap : K.card ≤ 2*d + E
  size : 2*d ≤ K.card + E
  kind : (H = B ∧
      (∀ a ∈ K \ H, B.card ≤ (outNeighbors D B a).card + E) ∧
      (∀ b ∈ B, B.card ≤ (inNeighbors D (K \ H) b).card + E)) ∨
    (H ≠ B ∧
      (∀ w ∈ H \ B, (H \ B).card ≤ 2*(outNeighbors D (H \ B) w).card + E) ∧
      (∀ w ∈ H \ B, (H \ B).card ≤ 2*(inNeighbors D (H \ B) w).card + E) ∧
      (∀ b ∈ B, (H \ B).card ≤ (inNeighbors D (H \ B) b).card + E) ∧
      (∀ a ∈ K \ H, d ≤ (outNeighbors D H a).card + E))

end Jackson
