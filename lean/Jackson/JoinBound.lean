import Jackson.Supply
import Jackson.Substitution
import Jackson.JoinInsertion

/-! A uniform finite version of the auxiliary cycle construction.
The loose constants keep the two reservations and the forbidden sets
strictly within the available degrees. -/
namespace Jackson.Joining
open Finset

theorem tests_fit (n : ℕ) (large : 1000000000 ≤ n) : n*n ≤ 2^(n/1000000) := by
  let r := n/1000000 - 60
  have hr : 4 ≤ r := by unfold r; omega
  have eq : n/1000000 = r+60 := by unfold r; omega
  have hn : n ≤ r*2^30 := by
    rw [show (2:ℕ)^30 = 1073741824 by decide]
    unfold r
    omega
  calc
    _ ≤ r*2^30 * (r*2^30) := Nat.mul_le_mul hn hn
    _ = r*r * 2^60 := by
      rw [show 60 = 30+30 by decide, pow_add]
      ring
    _ ≤ 2^r * 2^60 := Nat.mul_le_mul_right _ (Substitution.square_bound r hr)
    _ = _ := by rw [← pow_add,eq]

theorem Dense.span {V : Type*} [DecidableEq V] {G : V → V → Prop} {B X : Finset V}
    {e : ℕ} (h : Dense G B e) (dis : Disjoint B X)
    (margin : 1000000000*(e + X.card + 1) ≤ B.card)
    (extra : ∀ x ∈ X, B.card ≤ 100 * (inNeighbors G B x).card ∧
      B.card ≤ 100 * (outNeighbors G B x).card) : Span G (B ∪ X) := by
  have sup : Supply G B X := by
    apply h.supply (t := B.card/1000000)
    · omega
    · omega
    · exact tests_fit _ (by omega)
    · intro x hx
      obtain ⟨_,_⟩ := extra x hx
      omega
  exact sup.span dis h.loopless

end Jackson.Joining
