import Jackson.Selection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The adaptive choice argument of §4.1

Record the choices in reverse order. Thus the previous history is available
both to the rule for the next pool and to the success test at that step.
-/

namespace Jackson.Selection.Adaptive

open Finset Real
open scoped Classical

variable {A I : Type*}

def Legal (pool : List A → Finset A) : List A → Prop
  | [] => True
  | a :: l => Legal pool l ∧ a ∈ pool l

noncomputable def hits (good : I → List A → A → Prop) (i : I) : List A → ℕ
  | [] => 0
  | a :: l => hits good i l + if good i l a then 1 else 0

noncomputable def weight (good : I → List A → A → Prop) (l : List A) (i : I) :=
  (1 / 2 : ℝ) ^ hits good i l

variable {tests : Finset I} {pool : List A → Finset A} {good : I → List A → A → Prop}
    {c : ℝ} {m : ℕ}

theorem average (l : List A) (ne : (pool l).Nonempty)
    (freq : ∀ i ∈ tests, c * (pool l).card ≤ ((pool l).filter (good i l)).card) :
    ∃ a ∈ pool l, (∑ i ∈ tests, weight good (a :: l) i) ≤
      (1 - c/2) * (∑ i ∈ tests, weight good l i) := by
  have one (i) (hi : i ∈ tests) :
      ∑ a ∈ pool l, weight good (a :: l) i ≤
        (pool l).card * ((1 - c/2) * weight good l i) := by
    have split : (∑ a ∈ pool l, weight good (a :: l) i) +
        ((pool l).filter (good i l)).card * (weight good l i / 2) =
        (pool l).card * weight good l i := by
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const, sum_filter,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro a _
      by_cases h : good i l a <;> simp [weight, hits, h, pow_succ]
      ring
    have pos : 0 ≤ weight good l i := by unfold weight; positivity
    linarith only [split, mul_le_mul_of_nonneg_right (freq i hi) pos]
  by_contra! h
  have contra := sum_lt_sum_of_nonempty ne h
  rw [sum_const, nsmul_eq_mul, sum_comm] at contra
  have bound := sum_le_sum one
  rw [← mul_sum, ← mul_sum] at bound
  exact contra.not_ge bound

/-- The availability hypothesis is required only on legal histories. -/
def Available (tests : Finset I) (pool : List A → Finset A)
    (good : I → List A → A → Prop) (c : ℝ) (m : ℕ) : Prop :=
  ∀ l, Legal pool l → l.length < m →
    (pool l).Nonempty ∧ ∀ i ∈ tests, c * (pool l).card ≤ ((pool l).filter (good i l)).card

/-- The first weight bound in §4.1, with no restriction on the dependence
of the next choice on previous choices. -/
theorem aggregate (step : Available tests pool good c m) (upper : c ≤ 1) :
    ∀ j ≤ m, ∃ l, Legal pool l ∧ l.length = j ∧
      (∑ i ∈ tests, weight good l i) ≤ tests.card * (1 - c/2)^j := by
  intro j hj
  induction j with
  | zero => exact ⟨[], trivial, rfl, by simp [weight, hits]⟩
  | succ j ih =>
    obtain ⟨l,hl,size,bound⟩ := ih (by omega)
    obtain ⟨ne,freq⟩ := step l hl (by omega)
    obtain ⟨a,ha,improve⟩ := average l ne freq
    refine ⟨a :: l, ⟨hl,ha⟩, by simp [size], improve.trans ?_⟩
    apply (mul_le_mul_of_nonneg_left bound (show 0 ≤ 1 - c/2 by linarith)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Compare the aggregate weight with the claimed threshold. The last
exponential is 2 to the power −cm/2. -/
theorem compare (N : ℕ) (upper : c ≤ 1)
    (few : log N < (1 - log 2)*c*m/2) :
    (N : ℝ) * (1 - c/2)^m ≤ N * exp (-(c*m/2)) ∧
    (N : ℝ) * exp (-(c*m/2)) < exp (-(c*m/2) * log 2) := by
  constructor
  · have le : 1 - c/2 ≤ exp (-(c/2)) := by linarith [add_one_le_exp (-(c/2))]
    rw [show -(c*m/2) = (m : ℝ) * -(c/2) by ring, exp_nat_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) le _) (Nat.cast_nonneg _)
  · apply (mul_lt_mul_of_pos_right (lt_exp_of_log_lt few) (exp_pos _)).trans_le
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))

/-- Finite version of the choice principle. -/
theorem choice (step : Available tests pool good c m)
    (few : log tests.card < (1 - log 2)*c*m/2) :
    ∃ l, Legal pool l ∧ l.length = m ∧
      ∀ i ∈ tests, c*m/2 ≤ (hits good i l : ℝ) := by
  by_cases ne : tests.Nonempty
  · by_cases hm : m = 0
    · exact ⟨[],trivial,hm.symm,by simp [hm,hits]⟩
    have upper : c ≤ 1 := by
      obtain ⟨i,hi⟩ := ne
      obtain ⟨hs,hf⟩ := step [] trivial (by simp [Nat.pos_of_ne_zero hm])
      have pos : 0 < ((pool []).card : ℝ) := by exact_mod_cast card_pos.mpr hs
      have lim : (((pool []).filter (good i [])).card : ℝ) ≤ (pool []).card := by
        exact_mod_cast card_filter_le _ _
      apply le_of_mul_le_mul_right _ pos
      rw [one_mul]
      exact (hf i hi).trans lim
    obtain ⟨l,hl,size,bound⟩ := aggregate step upper m le_rfl
    obtain ⟨a,b⟩ := compare tests.card upper few
    refine ⟨l,hl,size,?_⟩
    intro i hi
    have single : weight good l i ≤ ∑ j ∈ tests, weight good l j :=
      single_le_sum (f := weight good l) (by intro j _; unfold weight; positivity) hi
    have gt := ((single.trans bound).trans a).trans_lt b
    have hit := log_lt_log (show 0 < weight good l i by unfold weight; positivity) gt
    rw [weight, log_pow, one_div, log_inv, log_exp] at hit
    apply le_of_mul_le_mul_right _ (log_pos (show (1 : ℝ) < 2 by norm_num))
    linarith
  · have h : Available tests pool good 1 m := by
      intro l hl small
      exact ⟨(step l hl small).1,fun i hi => (ne ⟨i,hi⟩).elim⟩
    obtain ⟨l,hl,size,_⟩ := aggregate h le_rfl m le_rfl
    exact ⟨l,hl,size,fun i hi => (ne ⟨i,hi⟩).elim⟩

open Filter Asymptotics

/-- The manuscript's choice principle for log N = o(m). The threshold
depends on c and the size function N and works for every adaptive rule. -/
theorem simultaneous (c : ℝ) (hc : 0 < c) (N : ℕ → ℕ)
    (small : (fun m => log (N m)) =o[atTop] (fun m => (m : ℝ))) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (tests : Finset I) (pool : List A → Finset A)
      (good : I → List A → A → Prop), tests.card = N m → Available tests pool good c m →
      ∃ l, Legal pool l ∧ l.length = m ∧
        ∀ i ∈ tests, c*m/2 ≤ (hits good i l : ℝ) := by
  have lg : log 2 < 1 := by
    linarith [log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)]
  let ε := (1-log 2)*c/4
  have hp : 0 < ε := div_pos (mul_pos (sub_pos.mpr lg) hc) (by norm_num)
  obtain ⟨m₀,lim⟩ := eventually_atTop.mp (small.def hp)
  refine ⟨m₀+1, ?_⟩
  intro m hm tests pool good size step
  apply choice step
  rw [size]
  have h := lim m (by omega)
  rw [Real.norm_natCast, Real.norm_eq_abs] at h
  have pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have slack := mul_pos hp pos
  have bound := (le_abs_self _).trans h
  unfold ε at bound slack
  linarith
end Jackson.Selection.Adaptive
