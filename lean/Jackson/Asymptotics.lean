import Jackson.ExactJoinLimit
import Jackson.ExactRooted

/-! Agreement between the integral and real formulations of the
uniform error bounds in Sections 4–6. -/
namespace Jackson
open Filter Asymptotics
variable {d e : ℕ → ℕ}

theorem grows_iff : Grows d ↔ Tendsto d atTop atTop := by
  rw [tendsto_atTop]
  exact forall_congr' (fun _ => eventually_atTop.symm)

theorem sublinear_iff : Sublinear d e ↔
    (fun n => (e n : ℝ)) =o[atTop] (fun n => (d n : ℝ)) := by
  constructor
  · intro h
    apply isLittleO_iff.mpr
    intro ε pos
    let j := ⌈1/ε⌉₊
    have scale : 1 ≤ (j : ℝ)*ε := (div_le_iff₀ pos).mp (Nat.le_ceil _)
    obtain ⟨N,hN⟩ := h j
    apply eventually_atTop.mpr
    refine ⟨N,?_⟩
    intro n hn
    rw [Real.norm_natCast, Real.norm_natCast]
    have le : (j : ℝ)*e n ≤ d n := by exact_mod_cast hN n hn
    have upper := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α := ℝ) (e n))
    linarith only [upper,mul_le_mul_of_nonneg_left le pos.le]
  intro h j
  have pos : (0 : ℝ) < ↑(j+1 : ℕ) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.def (one_div_pos.mpr pos))
  refine ⟨N,fun n hn => ?_⟩
  have le := hN n hn
  rw [Real.norm_natCast,Real.norm_natCast,one_div,inv_mul_eq_div] at le
  have := (le_div_iff₀ pos).mp le
  have bound : e n * (j+1) ≤ d n := by exact_mod_cast this
  rw [Nat.mul_comm,Nat.add_mul,Nat.one_mul] at bound
  omega

end Jackson
