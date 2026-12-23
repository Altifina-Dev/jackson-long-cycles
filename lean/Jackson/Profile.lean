import Jackson.Successors
import Jackson.Finish

/-! The two alternatives of Definition 13 with a common error E.
Bounds on the outdegrees in W follow by subtracting the number of pairs
from the floor. All inequalities are integral. -/

namespace Jackson

structure GroupProfile {V : Type*} [DecidableEq V] (D : V → V → Prop)
    (K H B : Finset V) (s : V → V) (k E : ℕ) : Prop where
  base : Packing.Base D K H B s
  cap : K.card ≤ 2*k
  size : 2*k ≤ K.card + E
  floor : ∀ a ∈ K \ B, k ≤ (outNeighbors D H a).card + E
  kind : (H = B ∧ (∀ b ∈ B, B.card ≤ (inNeighbors D (K \ H) b).card + E) ∧
      10^15*(E+1) ≤ k) ∨
    (10^15*(E+1) ≤ (H \ B).card ∧
      (∀ b ∈ B, (H \ B).card ≤ (inNeighbors D (H \ B) b).card + E) ∧
      (∀ w ∈ H \ B, (H \ B).card ≤ 2*(inNeighbors D (H \ B) w).card + E))

end Jackson
