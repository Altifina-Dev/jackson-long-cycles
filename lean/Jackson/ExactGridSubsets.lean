import Jackson.SubstitutionRoute
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-! The fixed-size subsets in the ordered substitutions argument, §4.1.
Use s = n + 1 and write a/b for the allowed fraction 1 − β of
nonchildren, counting the vertex itself. All counts are integral. -/

namespace Jackson.Substitution

open Finset
open scoped Classical

variable {m n a b u v : ℕ} {G : Fin m → Fin m → Prop}

/-- Sampling without replacement. Each successive factor has at most
the original ratio, including when fewer than n choices remain. -/
theorem choose_ratio (le : a ≤ b) (h : b*u ≤ a*v) (n : ℕ) :
    b^n * u.choose n ≤ a^n * v.choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : b*(u-n) ≤ a*(v-n) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have := Nat.mul_le_mul_right n le
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    rw [mul_assoc, Nat.choose_succ_right_eq, mul_assoc (a^_), Nat.choose_succ_right_eq,
      pow_succ, pow_succ]
    calc
      _ = b^n * u.choose n * (b*(u-n)) := by ring
      _ ≤ a^n * v.choose n * (a*(v-n)) := Nat.mul_le_mul ih step
      _ = _ := by ring

/-- All s-subsets of X containing a prescribed support A. -/
def containing {V : Type*} [DecidableEq V] (X A : Finset V) (s : ℕ) :=
  (X.powersetCard s).filter (fun T => A ⊆ T)

theorem card_containing {V : Type*} [DecidableEq V] {X A : Finset V} {s : ℕ}
    (sub : A ⊆ X) (size : A.card ≤ s) :
    (containing X A s).card = (X.card - A.card).choose (s - A.card) := by
  rw [← card_sdiff_of_subset sub, ← card_powersetCard]
  apply card_bij (fun T _ => T \ A)
  · intro T ht
    obtain ⟨ht, at'⟩ := mem_filter.mp ht
    obtain ⟨tx, ts⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ tx, by
      rw [card_sdiff_of_subset at', ts]⟩
  · intro T ht U hu eq
    have a1 := (mem_filter.mp ht).2
    have a2 := (mem_filter.mp hu).2
    exact (sdiff_union_of_subset a1).symm.trans
      ((congrArg (· ∪ A) eq).trans (sdiff_union_of_subset a2))
  intro R hr
  obtain ⟨rx, rs⟩ := mem_powersetCard.mp hr
  have dis : Disjoint R A := disjoint_left.mpr fun _ h => (mem_sdiff.mp (rx h)).2
  refine ⟨R ∪ A, mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨union_subset (rx.trans sdiff_subset) sub, ?_⟩, subset_union_right⟩, ?_⟩
  · rw [card_union_of_disjoint dis, rs, Nat.sub_add_cancel size]
  ext x
  simp only [mem_sdiff, mem_union]
  have no : x ∈ R → x ∉ A := fun h => (mem_sdiff.mp (rx h)).2
  tauto

noncomputable def missedSets (G : Fin m → Fin m → Prop) (n : ℕ) (x : Fin m) :=
  containing (univ.filter (fun y => ¬ G x y)) {x} (n+1)

noncomputable def positiveSets (G : Fin m → Fin m → Prop) (n : ℕ) :=
  ((univ : Finset (Fin m)).powersetCard (n+1)).filter
    (fun T => ∀ x ∈ T, ∃ y ∈ T, G x y)

/-- For a fixed x at most an (a/b)^n fraction of the subsets through x
have no child of x. The denominator counts exactly the sets through x. -/
theorem missedSets_bound (le : a ≤ b) (loop : ∀ x, ¬ G x x)
    (miss : ∀ x, b * (univ.filter (fun y => ¬ G x y)).card ≤ a*m)
    (n : ℕ) (x : Fin m) :
    b^n * (missedSets G n x).card ≤ a^n * (m-1).choose n := by
  let T := univ.filter (fun y => ¬ G x y)
  have sub : ({x} : Finset (Fin m)) ⊆ T :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, loop x⟩)
  change b^n * (containing T {x} (n+1)).card ≤ _
  rw [card_containing sub (by simp), card_singleton, Nat.add_sub_cancel]
  apply choose_ratio le
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one]
  have : b*T.card ≤ a*m := miss x
  omega

/-- More than half the s-subsets have positive minimum outdegree. -/
theorem majority_subsets (le : a ≤ b) (loop : ∀ x, ¬ G x x)
    (miss : ∀ x, b * (univ.filter (fun y => ¬ G x y)).card ≤ a*m)
    (gap : 2*(n+1)*a^n < b^n) (size : n+1 ≤ m) :
    m.choose (n+1) < 2*(positiveSets G n).card := by
  let bad := univ.biUnion (missedSets G n)
  have upper : b^n * bad.card ≤ (n+1)*a^n * m.choose (n+1) := by
    have cnt : m * (m-1).choose n = m.choose (n+1) * (n+1) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using
        Nat.add_one_mul_choose_eq (m-1) n
    calc
      _ ≤ b^n * ∑ x, (missedSets G n x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x, b^n * (missedSets G n x).card := by rw [mul_sum]
      _ ≤ ∑ _x : Fin m, a^n * (m-1).choose n :=
        sum_le_sum (fun x _ => missedSets_bound le loop miss n x)
      _ = m * (a^n * (m-1).choose n) := by simp
      _ = a^n * (m * (m-1).choose n) := by ring
      _ = _ := by rw [cnt]; ring
  have few : 2*bad.card < m.choose (n+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := b^n)
    calc
      _ = 2*(b^n*bad.card) := by ring
      _ ≤ 2*((n+1)*a^n*m.choose (n+1)) := Nat.mul_le_mul_left _ upper
      _ = 2*(n+1)*a^n*m.choose (n+1) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right gap (Nat.choose_pos size)
  have sub : (univ : Finset (Fin m)).powersetCard (n+1) ⊆ positiveSets G n ∪ bad := by
    intro T ht
    by_cases good : ∀ x ∈ T, ∃ y ∈ T, G x y
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, good⟩)
    push Not at good
    obtain ⟨x, hx, no⟩ := good
    exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨fun y hy => mem_filter.mpr ⟨mem_univ _, no y hy⟩,
        (mem_powersetCard.mp ht).2⟩, singleton_subset_iff.mpr hx⟩⟩)
  have total := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at total
  omega

end Jackson.Substitution
