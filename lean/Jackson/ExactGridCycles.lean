import Jackson.ExactGridSubsets

/-! Counting ordered auxiliary cycles, with the first vertex active.
Here s = n + 1 and j = k + 1. -/

namespace Jackson.Substitution

open Finset
open scoped Classical

variable {m n k a b : ℕ} {G : Fin m → Fin m → Prop} {A : Fin m → Prop}

noncomputable def cycleTuples (G : Fin m → Fin m → Prop) (A : Fin m → Prop) (k : ℕ) :=
  univ.filter (fun t : Sample k m =>
    Function.Injective t ∧ A (t 0) ∧ ∀ i, G (t i) (t (next i)))

noncomputable def withCycle (G : Fin m → Fin m → Prop) (A : Fin m → Prop) (n k : ℕ) :=
  (cycleTuples G A k).biUnion (fun t => containing univ (univ.image t) (n+1))

private theorem next_add (i j : Fin (k+1)) : next (i+j) = next i + j := by
  apply Fin.ext
  rw [next_val, Fin.val_add, Fin.val_add, next_val, Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- A positive-outdegree subset contains a cycle, which we rotate to
begin at a vertex minimizing its deletion rank. -/
theorem subset_cycle (rank : Fin m → ℕ)
    (down : ∀ x y, G x y → ¬ A x → rank y < rank x)
    {T : Finset (Fin m)} (ht : T ∈ positiveSets G n) :
    ∃ k ≤ n, T ∈ withCycle G A n k := by
  obtain ⟨ht, out⟩ := mem_filter.mp ht
  have size := (mem_powersetCard.mp ht).2
  let e := T.orderEmbOfFin size
  have mem : ∀ i, e i ∈ T := fun i => T.orderEmbOfFin_mem size i
  have step : ∀ i, ∃ j, G (e i) (e j) := by
    intro i
    obtain ⟨y, hy, edge⟩ := out _ (mem i)
    have inRange : y ∈ Set.range e := by
      rw [show Set.range e = ↑T from T.range_orderEmbOfFin size]
      exact hy
    obtain ⟨j, hj⟩ := inRange
    exact ⟨j, by rwa [show e j = y from hj]⟩
  choose φ arrows using step
  obtain ⟨k, hk, ρ, inj, follow⟩ := orbit φ
  let v := fun i => e (ρ i)
  have link (i) : G (v i) (v (next i)) := by
    have := arrows (ρ i)
    rwa [follow] at this
  obtain ⟨i, _, least⟩ := exists_min_image univ (fun j => rank (v j)) univ_nonempty
  have act : A (v i) := by
    by_contra no
    exact (down _ _ (link i) no).not_ge (least (next i) (mem_univ _))
  let t : Sample k m := fun j => v (j+i)
  have cyc : t ∈ cycleTuples G A k := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, by simpa [t] using act, ?_⟩
    · intro p q eq
      exact add_right_cancel (inj (e.injective eq))
    intro j
    have := link (j+i)
    rwa [next_add] at this
  refine ⟨k, hk, mem_biUnion.mpr ⟨t, cyc, mem_filter.mpr ⟨ht, ?_⟩⟩⟩
  intro x hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  exact mem _

/-- A fixed ordered tuple of distinct vertices lies in exactly the
claimed number of subsets. -/
theorem containing_tuple {t : Sample k m} (inj : Function.Injective t) (le : k ≤ n) :
    (containing univ (univ.image t) (n+1)).card =
      (m-(k+1)).choose (n+1-(k+1)) := by
  have size : (univ.image t).card = k+1 := by rw [card_image_of_injective _ inj]; simp
  rw [card_containing (subset_univ _) (by omega), size, card_univ, Fintype.card_fin]

/-- At least one length occurs on more than a 1/(2s) fraction of
s-subsets. Pigeonholing counts sets containing a cycle of that length,
regardless of how many such cycles each one has. -/
theorem frequent_length (loop : ∀ x, ¬ G x x)
    (rank : Fin m → ℕ) (down : ∀ x y, G x y → ¬ A x → rank y < rank x)
    (many : m.choose (n+1) < 2*(positiveSets G n).card) :
    ∃ k ≤ n, 1 ≤ k ∧ m.choose (n+1) < 2*(n+1)*(withCycle G A n k).card := by
  have sub : positiveSets G n ⊆ (range (n+1)).biUnion (withCycle G A n) := by
    intro T ht
    obtain ⟨k, hk, good⟩ := subset_cycle rank down ht
    exact mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), good⟩
  obtain ⟨k, hk, best⟩ := exists_max_image (range (n+1))
    (fun j => (withCycle G A n j).card) (by exact ⟨0, by simp⟩)
  have total : (positiveSets G n).card ≤ (n+1)*(withCycle G A n k).card := by
    apply ((card_le_card sub).trans card_biUnion_le).trans
    simpa using sum_le_sum best
  have freq : m.choose (n+1) < 2*(n+1)*(withCycle G A n k).card := by
    rw [mul_assoc]
    exact many.trans_le (Nat.mul_le_mul_left _ total)
  refine ⟨k, Nat.le_of_lt_succ (mem_range.mp hk), ?_, freq⟩
  by_contra! h
  have zero : k = 0 := by omega
  subst k
  have nonempty : 0 < (withCycle G A n 0).card := by
    by_contra! empty
    rw [show (withCycle G A n 0).card = 0 by omega, mul_zero] at freq
    omega
  obtain ⟨T, ht⟩ := card_pos.mp nonempty
  obtain ⟨t, hc, _⟩ := mem_biUnion.mp ht
  have e := (mem_filter.mp hc).2.2.2 0
  exact loop _ (by simpa [next] using e)

def tupleFactor (s j : ℕ) := 2*s*s.choose j*j^j

/-- An explicit lower bound of order m^j on the distinct ordered tuples. -/
theorem tuple_count (le : k ≤ n) (size : n+1 ≤ m)
    (freq : m.choose (n+1) < 2*(n+1)*(withCycle G A n k).card) :
    m^(k+1) ≤ tupleFactor (n+1) (k+1) * (cycleTuples G A k).card := by
  let s := n+1
  let j := k+1
  let T := cycleTuples G A k
  let r := (m-j).choose (s-j)
  have js : j ≤ s := Nat.succ_le_succ le
  have sm : s ≤ m := size
  have jr : j ≤ m := js.trans sm
  have rp : 0 < r := Nat.choose_pos (show s-j ≤ m-j by omega)
  have count : (withCycle G A n k).card ≤ T.card*r := by
    apply card_biUnion_le.trans
    have each : ∀ t ∈ T, (containing univ (univ.image t) s).card = r :=
      fun _ ht => containing_tuple (mem_filter.mp ht).2.1 le
    exact le_of_eq (sum_const_nat each)
  have bound : m.choose j ≤ 2*s*s.choose j*T.card := by
    apply Nat.le_of_mul_le_mul_right _ rp
    calc
      _ = m.choose s * s.choose j := (Nat.choose_mul js).symm
      _ ≤ (2*s*(T.card*r)) * s.choose j :=
        Nat.mul_le_mul_right _ (freq.le.trans (Nat.mul_le_mul_left _ count))
      _ = _ := by ring
  have lower := choose_ratio (a := j) (b := m) (u := j) (v := m) jr
    (Nat.mul_comm m j).le j
  rw [Nat.choose_self, mul_one] at lower
  exact lower.trans ((Nat.mul_le_mul_left _ bound).trans_eq
    (show j^j*(2*s*s.choose j*T.card) = tupleFactor s j*T.card by unfold tupleFactor; ring))

theorem many_tuples (le : a ≤ b) (loop : ∀ x, ¬ G x x)
    (miss : ∀ x, b * (univ.filter (fun y => ¬ G x y)).card ≤ a*m)
    (gap : 2*(n+1)*a^n < b^n) (size : n+1 ≤ m)
    (rank : Fin m → ℕ) (down : ∀ x y, G x y → ¬ A x → rank y < rank x) :
    ∃ k ≤ n, 1 ≤ k ∧
      m^(k+1) ≤ tupleFactor (n+1) (k+1) * (cycleTuples G A k).card := by
  obtain ⟨k, hk, pos, freq⟩ := frequent_length loop rank down (majority_subsets le loop miss gap size)
  exact ⟨k, hk, pos, tuple_count hk size freq⟩

end Jackson.Substitution
