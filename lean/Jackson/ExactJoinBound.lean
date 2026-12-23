import Jackson.JoinRows

/-! A variable lower fraction of links in the auxiliary graph of Lemma 14.
The constant C can be arbitrarily large. Taking fewer reservations than
in the fixed-fraction application leaves enough links at every extra row. -/

namespace Jackson.Joining

open Finset

/-- A bound for the simultaneous tests with any fixed sampling fraction. -/
theorem tests_fit_fraction {n m : ℕ} (hm : 0 < m) (large : 8*m*m ≤ n) :
    n*n ≤ 2^(n/m) := by
  let r := n/m - 4*m
  have ht := (Nat.le_div_iff_mul_le hm).mpr large
  have hr : 4 ≤ r := by unfold r; omega
  have eq : n/m = 4*m + r := by unfold r; omega
  have hn : n ≤ 4*m*r := by
    have a : n/m+1 ≤ 4*r := by omega
    calc
      _ ≤ (n/m+1)*m := (Nat.lt_mul_div_succ n hm).le.trans_eq (Nat.mul_comm _ _)
      _ ≤ 4*r*m := Nat.mul_le_mul_right _ a
      _ = _ := by ring
  calc
    _ ≤ 4*m*r * (4*m*r) := Nat.mul_le_mul hn hn
    _ = (4*m*(4*m)) * (r*r) := by ring
    _ ≤ 2^(4*m) * 2^r := Nat.mul_le_mul (Substitution.square_bound _ (by omega))
      (Substitution.square_bound _ hr)
    _ = _ := by rw [← pow_add, eq]

/-- Every extra path needs at least a 1/C fraction of the base paths in
each direction. The only other size conditions are a constant lower
bound on the number of base paths and small relative error and loss. -/
theorem Dense.span_fraction {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B X : Finset V} {e C : ℕ} (h : Dense G B e) (dis : Disjoint B X)
    (pos : 0 < C) (large : 8*(1000000*C)*(1000000*C) ≤ B.card)
    (small : (2*e + X.card + 1)*(1000000*C) ≤ B.card)
    (extra : ∀ x ∈ X, B.card ≤ C * (inNeighbors G B x).card ∧
      B.card ≤ C * (outNeighbors G B x).card) : Span G (B ∪ X) := by
  let m := 1000000*C
  let t := B.card/m
  have mp : 0 < m := by unfold m; omega
  have lower : 2*e + X.card + 1 ≤ t := (Nat.le_div_iff_mul_le mp).mpr small
  have upper : (1000000*t)*C ≤ B.card := by
    rw [mul_right_comm]
    exact Nat.mul_div_le _ _
  have bound : 1000000*t ≤ B.card :=
    (Nat.le_mul_of_pos_right _ pos).trans upper
  have sup : Supply G B X := by
    apply h.supply (t := t)
    · omega
    · omega
    · exact tests_fit_fraction mp large
    intro x hx
    have link : ∀ k : ℕ, B.card ≤ C*k → 4*(4*256*t + X.card) + 2 ≤ k := by
      intro k hk
      apply Nat.le_of_mul_le_mul_right _ pos
      exact (Nat.mul_le_mul_right C (show 4*(4*256*t + X.card) + 2 ≤ 1000000*t by omega)).trans
        (upper.trans (hk.trans_eq (Nat.mul_comm _ _)))
    exact ⟨link _ (extra x hx).1, link _ (extra x hx).2⟩
  exact sup.span dis h.loopless

end Jackson.Joining
