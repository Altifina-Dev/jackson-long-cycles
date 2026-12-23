import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous choices by weights (§4.1 and §4.3)

A test doubles its weight on each failure. This gives exactly the
manuscript's relative weights and keeps every calculation in the naturals.
The pool of candidates may depend on all choices already made.
-/

namespace Jackson.Selection
open Finset
open scoped Classical
variable {I A : Type*} {tests : Finset I} {pool : Finset A} {b t : ℕ}
    {good : I → A → Prop}

/-- At least a fraction 1/b of the choices pass each test. -/
def Frequent (tests : Finset I) (pool : Finset A) (good : I → A → Prop) (b : ℕ) :=
  ∀ i ∈ tests, pool.card ≤ b * (pool.filter (good i)).card

noncomputable def weight (good : I → A → Prop) (chosen : Finset A) (i : I) :=
  2 ^ (chosen.filter (fun a => ¬ good i a)).card

theorem average (hne : pool.Nonempty) (hb : 0 < b) (freq : Frequent tests pool good b)
    (w : I → ℕ) :
    ∃ a ∈ pool, b * (∑ i ∈ tests, if good i a then w i else 2*w i) ≤
      (2*b-1) * (∑ i ∈ tests, w i) := by
  have one (i) (hi : i ∈ tests) :
      ∑ a ∈ pool, b * (if good i a then w i else 2*w i) ≤
        pool.card * ((2*b-1)*w i) := by
    have split : (∑ a ∈ pool, b * (if good i a then w i else 2*w i)) +
        (pool.filter (good i)).card * (b*w i) = pool.card * (b*(2*w i)) := by
      rw [← sum_const_nat (s := pool.filter (good i)) (m := b*w i)
          (f := fun _ => b*w i) (fun _ _ => rfl), sum_filter, ← sum_add_distrib]
      apply sum_const_nat
      intro a _
      split <;> ring
    have count := Nat.mul_le_mul_right (w i) (freq i hi)
    have expand : 2*b-1+1 = 2*b := by omega
    nlinarith only [split, count,
      congrArg (fun x => pool.card * (x*w i)) expand]
  by_contra! h
  have contra := sum_lt_sum_of_nonempty hne h
  rw [sum_const_nat (s := pool) (m := (2*b-1) * (∑ i ∈ tests, w i)) (fun _ _ => rfl)] at contra
  simp_rw [mul_sum] at contra
  rw [sum_comm (s := pool)] at contra
  have bound := sum_le_sum one
  exact contra.not_ge bound

theorem choose_weighted [DecidableEq A] (ok : Finset A → Prop) (init : ok ∅)
    (hb : 0 < b) (m : ℕ)
    (step : ∀ S : Finset A, ok S → S.card < m →
      ∃ pool : Finset A, pool.Nonempty ∧ Frequent tests pool good b ∧
        ∀ a ∈ pool, a ∉ S ∧ ok (insert a S)) :
    ∀ j ≤ m, ∃ S : Finset A, ok S ∧ S.card = j ∧
      b^j * (∑ i ∈ tests, weight good S i) ≤ (2*b-1)^j * tests.card := by
  intro j hj
  induction j with
  | zero => exact ⟨∅,init,rfl,by simp [weight]⟩
  | succ j ih =>
    obtain ⟨S,hok,size,ineq⟩ := ih (by omega)
    obtain ⟨pool,hne,freq,allow⟩ := step S hok (by omega)
    obtain ⟨a,ha,improve⟩ := average hne hb freq (weight good S)
    obtain ⟨fresh,ok'⟩ := allow a ha
    have update (i : I) : weight good (insert a S) i =
        if good i a then weight good S i else 2*weight good S i := by
      have no : a ∉ S.filter (fun z => ¬ good i z) := fun h => fresh (mem_filter.mp h).1
      unfold weight
      rw [filter_insert]
      by_cases h : good i a <;> simp [h,card_insert_of_notMem no,pow_succ,Nat.mul_comm]
    refine ⟨insert a S, ok', by rw [card_insert_of_notMem fresh,size],?_⟩
    simp_rw [update, pow_succ]
    calc
      _ = b^j * (b * (∑ i ∈ tests, if good i a then weight good S i
          else 2*weight good S i)) := by ring
      _ ≤ b^j * ((2*b-1) * (∑ i ∈ tests, weight good S i)) :=
        Nat.mul_le_mul_left _ improve
      _ = (2*b-1) * (b^j * (∑ i ∈ tests, weight good S i)) := by ring
      _ ≤ (2*b-1) * ((2*b-1)^j * tests.card) := Nat.mul_le_mul_left _ ineq
      _ = _ := by ring

private theorem bernoulli (a n : ℕ) :
    a ^ n * (a + (n+1)) ≤ (a+1) ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a, pow_succ (a+1) (n+1)]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    nlinarith only [Nat.zero_le (a^n*(n+1))]

private theorem contraction (hb : 0 < b) :
    (2*b-1)^(2*b) * 2 ≤ (2*b)^(2*b) := by
  let a := 2*b-1
  have he : 2*b = a+1 := by unfold a; omega
  change a^(2*b) * 2 ≤ _
  rw [he, pow_succ a, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (show a*2 ≤ a+(a+1) by omega)).trans (bernoulli a a)

private theorem repeated (hb : 0 < b) (t : ℕ) :
    (2*b-1)^(4*b*t) * 2^(2*t) ≤ 2^(4*b*t) * b^(4*b*t) := by
  have h := Nat.pow_le_pow_left (contraction hb) (2*t)
  rw [mul_pow, ← pow_mul, ← pow_mul, show 2*b*(2*t) = 4*b*t by ring, mul_pow] at h
  exact h

/-- Four b t choices suffice for t successes per test when at most
two to the power t tests are present. No independence is assumed. -/
theorem simultaneous [DecidableEq A] (ok : Finset A → Prop) (init : ok ∅)
    (hb : 0 < b) (few : tests.card ≤ 2^t)
    (step : ∀ S : Finset A, ok S → S.card < 4*b*t →
      ∃ pool : Finset A, pool.Nonempty ∧ Frequent tests pool good b ∧
        ∀ a ∈ pool, a ∉ S ∧ ok (insert a S)) :
    ∃ S : Finset A, ok S ∧ S.card = 4*b*t ∧
      ∀ i ∈ tests, t ≤ (S.filter (good i)).card := by
  let m := 4*b*t
  obtain ⟨S,ho,hsize,hbound⟩ := choose_weighted ok init hb m step m le_rfl
  refine ⟨S,ho,hsize,?_⟩
  intro i hi
  let f := (S.filter (fun a => ¬ good i a)).card
  have single : 2^f ≤ ∑ j ∈ tests, weight good S j :=
    single_le_sum (f := weight good S) (fun _ _ => Nat.zero_le _) hi
  have all : b^m * 2^f ≤ (2*b-1)^m * 2^t :=
    ((Nat.mul_le_mul_left _ single).trans hbound).trans (Nat.mul_le_mul_left _ few)
  have ex : 2^(f+2*t) * b^m ≤ 2^(m+t) * b^m := by
    calc
      _ = b^m * 2^f * 2^(2*t) := by rw [pow_add]; ring
      _ ≤ (2*b-1)^m * 2^t * 2^(2*t) := Nat.mul_le_mul_right _ all
      _ = ((2*b-1)^m * 2^(2*t)) * 2^t := by ring
      _ ≤ (2^m * b^m) * 2^t := Nat.mul_le_mul_right _ (repeated hb t)
      _ = _ := by rw [pow_add]; ring
  have le := Nat.le_of_mul_le_mul_right ex (Nat.pow_pos hb)
  have hle : f + 2*t ≤ m+t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le
  have ct := card_filter_add_card_filter_not (s := S) (good i)
  change (S.filter (good i)).card + f = S.card at ct
  omega

end Jackson.Selection
