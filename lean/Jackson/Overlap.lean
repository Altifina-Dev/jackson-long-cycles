import Jackson.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The overlap count in §6.2. -/

namespace Jackson.Packing

open Finset

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S B Y : Finset V} {k M : ℕ}

omit [DecidableEq V] in
private theorem sum_const_card (B : Finset V) (m : ℕ) :
    (∑ _ ∈ B, m) = B.card * m := sum_const_nat (fun _ _ => rfl)

omit [DecidableEq V] in
private theorem internal_count (G : V → V → Prop) (B : Finset V) :
    ∑ x ∈ B, (inNeighbors G B x).card = ∑ x ∈ B, (outNeighbors G B x).card := by
  classical
  simp only [inNeighbors, outNeighbors, flip, card_eq_sum_ones, sum_filter]
  exact sum_comm

private theorem oriented_count (orient : Oriented G) (sub : B ⊆ Y) :
    2 * (∑ x ∈ B, (outNeighbors G Y x).card) + B.card * (B.card + 1) ≤
      2 * B.card * Y.card := by
  have localBound : ∀ x ∈ B, (outNeighbors G B x).card + (inNeighbors G B x).card + 1
      ≤ B.card := by
    intro x hx
    have dis : Disjoint (outNeighbors G B x) (inNeighbors G B x) := by
      exact disjoint_left.mpr fun _ hy hz =>
        orient (mem_outNeighbors.mp hy).2 (mem_inNeighbors.mp hz).2
    have no : x ∉ outNeighbors G B x ∪ inNeighbors G B x := by
      have noLoop : ¬ G x x := fun e => orient e e
      simp [noLoop]
    rw [← card_union_of_disjoint dis, ← card_insert_of_notMem no]
    apply card_le_card
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    rcases mem_union.mp hy with h | h
    · exact (mem_outNeighbors.mp h).1
    · exact (mem_inNeighbors.mp h).1
  have extensionBound : ∀ x ∈ B, (outNeighbors G Y x).card + B.card ≤
      (outNeighbors G B x).card + Y.card := by
    intro x _
    have h : outNeighbors G Y x ⊆ outNeighbors G B x ∪ (Y \ B) := by
      intro y hy
      obtain ⟨hy, e⟩ := mem_outNeighbors.mp hy
      by_cases h : y ∈ B
      · exact mem_union_left _ (mem_outNeighbors.mpr ⟨h, e⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hy, h⟩)
    have h₁ := (card_le_card h).trans (card_union_le _ _)
    have h₂ := card_sdiff_add_card_eq_card sub
    omega
  have a := sum_le_sum localBound
  have b := sum_le_sum extensionBound
  simp only [sum_add_distrib, internal_count, sum_const_card] at a b
  nlinarith

noncomputable def deficient (G : V → V → Prop) (S B : Finset V) (k : ℕ) :=
  B.filter (fun x => (outNeighbors G S x).card < k)

omit [DecidableEq V] in
private theorem degree_count
    (floorBound : ∀ x ∈ B, k ≤ (outNeighbors G S x).card + (M - 1))
    (children : ∀ x ∈ B, outNeighbors G S x ⊆ Y) :
    B.card * k ≤ (∑ x ∈ B, (outNeighbors G Y x).card) +
      (deficient G S B k).card * (M - 1) := by
  have bound : ∀ x ∈ B, k ≤ (outNeighbors G Y x).card +
      (if (outNeighbors G S x).card < k then M - 1 else 0) := by
    intro x hx
    have step : outNeighbors G S x ⊆ outNeighbors G Y x := by
      exact fun _ hy => mem_outNeighbors.mpr ⟨children x hx hy, (mem_outNeighbors.mp hy).2⟩
    have h₁ := card_le_card step
    have h₂ := floorBound x hx
    split <;> omega
  have := sum_le_sum bound
  rw [sum_add_distrib, ← sum_filter] at this
  simpa only [deficient, sum_const_card] using this

private theorem impossible_numbers {n b t e : ℕ}
    (pos : 1 ≤ M) (big : k ≤ n) (size : 2 * n + M ≤ b + 2 * k)
    (few : t + k ≤ n + 2)
    (lower : b * k ≤ e + t * (M - 1))
    (upper : 2 * e + b * (b + 1) ≤ 2 * b * n) : False := by
  have diff : 3 * M < M * M + 4 := by
    by_cases h : 3 ≤ M
    · have := Nat.mul_le_mul_right M h
      omega
    have : M = 1 ∨ M = 2 := by omega
    rcases this with rfl | rfl <;> decide
  have a := Nat.mul_le_mul_left b size
  have c := Nat.mul_le_mul_right (M + 1) size
  have d := Nat.mul_le_mul_right (M - 1) few
  have u : M - 1 + 1 = M := by omega
  nlinarith only [a, c, d, lower, upper, diff, big,
    congrArg (fun i => (n + 2) * i) u, congrArg (fun i => k * i) u]

/-- Every deficient vertex beyond the two exceptional children takes up
one unit of the slack between the size of the child set and the degree floor. -/
theorem overlap_impossible (orient : Oriented G) (pos : 1 ≤ M)
    (sub : B ⊆ Y) (size : 2 * Y.card + M ≤ B.card + 2 * k)
    (floorBound : ∀ x ∈ B, k ≤ (outNeighbors G S x).card + (M - 1))
    (children : ∀ x ∈ B, outNeighbors G S x ⊆ Y)
    {v : V} (full : k ≤ (outNeighbors G S v).card)
    (inside : outNeighbors G S v ⊆ Y)
    (few : (outNeighbors G S v ∩ deficient G S B k).card ≤ 2) : False := by
  have bad : deficient G S B k ⊆ Y := (filter_subset _ _).trans sub
  have h := card_union_add_card_inter (outNeighbors G S v) (deficient G S B k)
  have small := card_le_card (union_subset inside bad)
  exact impossible_numbers pos (full.trans (card_le_card inside)) size (by omega)
    (degree_count floorBound children) (oriented_count orient sub)

end Jackson.Packing
