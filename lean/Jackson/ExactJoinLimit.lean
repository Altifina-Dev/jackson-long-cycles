import Jackson.ExactJoin
import Jackson.ExactLimits

/-! The limiting form of Lemma 14 with both outcomes. The same inverse
constant c may be used for the lower bounds by increasing it. -/
namespace Jackson
open Finset Packing Joining
universe u

theorem lemma14 {d e missing extra : ℕ → ℕ} (large : Grows d) (small : Sublinear d e)
    (loss : Sublinear d missing) (few : Sublinear d extra) (c : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ {V : Type u} [DecidableEq V] {D : V → V → Prop}
      {K H B I X S : Finset V} {s f : V → V} {L : V → List V},
      DegreeGroups D K H B s (d i) (e i) → Oriented D →
      (H ≠ B → d i ≤ c*(H \ B).card) → Disjoint I X →
      (∀ x ∈ I, Simple K H B x (f x) (L x)) →
      (targets H B \ baseStarts H B I).card ≤ missing i → X.card ≤ extra i →
      (∀ x ∈ X, d i ≤ c * (inNeighbors (Steps D f) (baseStarts H B I) x).card ∧
        d i ≤ c * (outNeighbors (Steps D f) (baseStarts H B I) x).card) →
      (Family D S (I ∪ X) L f → ∃ p, Joined D D S (I ∪ X) L f p) ∧
      (∀ a b, Family (formalStep D a b) S (I ∪ X) L f →
        (∃ x ∈ X, ∃ l r, L x = l ++ a :: b :: r) →
        ∃ p l r, Joined D (formalStep D a b) S (I ∪ X) L f p ∧
          p.flatMap L = (l ++ [a]) ++ b :: r ∧
          Path D S b a ((b :: r) ++ (l ++ [a])) ∧
          ((b :: r) ++ (l ++ [a])).toFinset = S) := by
  obtain ⟨b,hb⟩ := joinThreshold_eventually (c+2) d e missing extra large small loss few
  obtain ⟨a,ha⟩ := small 1
  refine ⟨a+b,?_⟩
  intro i hi V dec D K H B I X S s f L g ho width dis simple missed count links
  have large' : d i ≤ (c+2)*(targets H B).card := by
    unfold targets
    split
    next eq =>
      have := ha i (by omega)
      have := g.size
      have := g.base.size
      have := congrArg Finset.card eq
      rw [Nat.add_mul]
      omega
    next ne =>
      exact (width ne).trans (Nat.mul_le_mul_right _ (by omega))
  have scale : joinThreshold (c+2)
      (e i + (targets H B \ baseStarts H B I).card + X.card) ≤ d i := by
    refine le_trans ?_ (hb i (by omega))
    unfold joinThreshold
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega)) _)
  have bound := g.admissible_of_linear simple (by omega : 0 < c+2) large' scale
    (fun x hx => ⟨(links x hx).1.trans (Nat.mul_le_mul_right _ (by omega)),
      (links x hx).2.trans (Nat.mul_le_mul_right _ (by omega))⟩)
  exact ⟨fun family => g.join ho family dis simple bound,
    fun _ _ family step => g.join_cut ho family dis simple bound step⟩

end Jackson
