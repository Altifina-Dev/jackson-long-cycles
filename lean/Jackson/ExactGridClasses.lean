import Jackson.ExactGridCycles
import Mathlib.Data.Nat.Sqrt

/-! The two counts of order m^(j−1/2), with j = k + 1. We use the
one-based number of each vertex and the exact integer characterization
of the floor of x divided by the square root of m. -/

namespace Jackson.Substitution

open Finset
open scoped Classical

variable {m k : ℕ} {f g : Sample k m}

/-- The bucket containing position x. -/
def bucket (m x : ℕ) := Nat.sqrt (x*x/m)

theorem bucket_bounds {x : ℕ} (hm : 0 < m) :
    bucket m x * bucket m x * m ≤ x*x ∧
      x*x < (bucket m x + 1)*(bucket m x + 1)*m := by
  constructor
  · exact (Nat.le_div_iff_mul_le hm).mp (Nat.sqrt_le _)
  · by_contra! h
    exact (Nat.lt_succ_sqrt (x*x/m)).not_ge ((Nat.le_div_iff_mul_le hm).mpr h)

theorem bucket_le {x : ℕ} (hm : 0 < m) (hx : x ≤ m) : bucket m x ≤ m.sqrt :=
  Nat.le_sqrt.mpr (Nat.le_of_mul_le_mul_right
    ((bucket_bounds (x := x) hm).1.trans (Nat.mul_le_mul hx hx)) hm)

/-- In a common bucket the shift is strictly less than the square root,
including when m is a perfect square. -/
theorem bucket_width {x y : ℕ} (hm : 0 < m) (xy : x ≤ y) (eq : bucket m x = bucket m y) :
    (y-x)*(y-x) < m := by
  let d := y-x
  let q := bucket m x
  have lo : q*q*m ≤ x*x := (bucket_bounds hm).1
  have hi : (x+d)*(x+d) < (q+1)*(q+1)*m := by
    have e : x+d = y := by unfold d; omega
    unfold q
    rw [e, eq]
    exact (bucket_bounds hm).2
  by_contra! bad
  change m ≤ d*d at bad
  have mix : q*m ≤ x*d := by
    apply Nat.mul_self_le_mul_self_iff.mp
    calc
      _ = q*q*m*m := by ring
      _ ≤ x*x*(d*d) := Nat.mul_le_mul lo bad
      _ = _ := by ring
  nlinarith only [lo, hi, mix, bad]

/-- The extra m in the difference code makes it nonnegative.
Only the k coordinates after the first need to be recorded. -/
abbrev ClassCode (k m : ℕ) := Fin (m.sqrt+1) × (Fin k → Fin (2*m))

def translationClass (f : Sample k m) : ClassCode k m :=
  (⟨bucket m ((f 0).val+1), Nat.lt_succ_of_le
    (bucket_le (by have := (f 0).isLt; omega) (f 0).isLt)⟩,
    fun i => ⟨(f i.succ).val + m - (f 0).val, by have := (f i.succ).isLt; omega⟩)

theorem classes_equal :
    translationClass f = translationClass g ↔
      bucket m ((f 0).val+1) = bucket m ((g 0).val+1) ∧
      ∀ i, (f i).val + (g 0).val = (g i).val + (f 0).val := by
  constructor
  · intro eq
    refine ⟨congrArg (fun c : ClassCode k m => c.1.val) eq, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ i =>
      have diff : (f i.succ).val + m - (f 0).val = (g i.succ).val + m - (g 0).val :=
        congrArg (fun c : ClassCode k m => (c.2 i).val) eq
      have := (f 0).isLt
      have := (g 0).isLt
      omega
  rintro ⟨bucketEq, diff⟩
  apply Prod.ext (Fin.ext bucketEq)
  funext i
  apply Fin.ext
  change (f i.succ).val + m - (f 0).val = (g i.succ).val + m - (g 0).val
  have := diff i.succ
  omega

theorem code_count : Fintype.card (ClassCode k m) = 2^k * (m^k * (m.sqrt+1)) := by
  unfold ClassCode
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, mul_pow]
  ring

theorem class_count (T : Finset (Sample k m)) :
    (T.image translationClass).card ≤ 2^k * (m^k * (m.sqrt+1)) := by
  rw [← code_count]
  exact card_le_univ _

/-- The ordered pair i,j puts the larger coordinate first. Allowing
equality also counts tuples with a repeated coordinate. -/
def tooClose (f : Sample k m) := ∃ i j, crowded (m.sqrt+1) f i j

theorem close_iff : tooClose f ↔ ∃ i j, i ≠ j ∧
    (f j).val ≤ (f i).val ∧ ((f i).val - (f j).val)^2 ≤ m := by
  simp only [tooClose, crowded, ← Nat.le_sqrt']
  exact exists_congr fun i => exists_congr fun j => by omega

theorem discarded_count (T : Finset (Sample k m)) :
    (T.filter tooClose).card ≤ (k+1)*(k+2) * (m^k * (m.sqrt+1)) := by
  let L := m.sqrt+1
  have sub : T.filter tooClose ⊆ univ.filter (fun f => ∃ i, cramped L f i) := by
    intro f hf
    obtain ⟨i, j, hit⟩ := (mem_filter.mp hf).2
    exact mem_filter.mpr ⟨mem_univ _, i, .inr ⟨j, hit⟩⟩
  have h := union_count (fun f : Sample k m => cramped L f) _ unsafe_count
  rw [Fintype.card_fin] at h
  exact ((card_le_card sub).trans h).trans_eq (by unfold L; ring)

/-- Give the two bounds in squared form, with no rounding terms. -/
theorem square_bounds (hm : 0 < m) (T : Finset (Sample k m)) :
    (T.filter tooClose).card ^ 2 ≤ (2*((k+1)*(k+2)))^2 * m^(2*k+1) ∧
    (T.image translationClass).card ^ 2 ≤ (2*2^k)^2 * m^(2*k+1) := by
  have round : m.sqrt + 1 ≤ 2*m.sqrt := by have := Nat.sqrt_pos.mpr hm; omega
  have scale (c d : ℕ) (h : d ≤ c*(m^k*(m.sqrt+1))) :
      d^2 ≤ (2*c)^2 * m^(2*k+1) := by
    calc
      _ ≤ (c*(m^k*(2*m.sqrt)))^2 := Nat.pow_le_pow_left
        (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ round))) 2
      _ = (2*c)^2 * m^(2*k) * m.sqrt^2 := by rw [Nat.mul_comm 2 k, pow_mul]; ring
      _ ≤ (2*c)^2 * m^(2*k) * m := Nat.mul_le_mul_left _ (Nat.sqrt_le' m)
      _ = _ := by rw [pow_succ m (2*k), mul_assoc]
  exact ⟨scale _ _ (discarded_count T), scale _ _ (class_count T)⟩

end Jackson.Substitution
