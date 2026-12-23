import Jackson.Basic

/-! The finite supply of arcs used in the auxiliary digraph of §4.3.
Here B indexes base paths, X indexes additional paths and s ↦ t s
lists the disjoint reserved arcs. -/

namespace Jackson.Joining

variable {V : Type*} [DecidableEq V]

open scoped Classical

structure Reserve (G : V → V → Prop) (B X : Finset V) (r : ℕ)
    (R : Finset V) (t : V → V) : Prop where
  nonempty : R.Nonempty
  tails : R ⊆ B
  heads : R.image t ⊆ B
  inj : Set.InjOn t ↑R
  apart : Disjoint R (R.image t)
  edges : ∀ s ∈ R, G s (t s)
  missing : ∀ u ∈ B, (B.filter (fun v => ¬ G u v ∧ ¬ G v u)).card ≤ r + 1
  slots : ∀ u ∈ B, ∀ v ∈ B, r + 1 ≤ (R.filter (fun s => G s u ∧ G v (t s))).card
  attach : ∀ x ∈ X, ∀ T : Finset V, T.card ≤ 4 * (R.card + X.card) →
    ∃ a ∈ B \ T, ∃ b ∈ B \ T, a ≠ b ∧ G a x ∧ G x b
  connect : ∀ u ∈ B, ∀ v ∈ B, ∀ T : Finset V, T.card ≤ 4 * (R.card + X.card) →
    ∃ a ∈ B \ T, ∃ b ∈ B \ T, a ≠ b ∧ G u a ∧ G a b ∧ G b v

def Supply (G : V → V → Prop) (B X : Finset V) : Prop :=
  ∃ r R t, Reserve G B X r R t

end Jackson.Joining
