import Mathlib.Tactic.Ring

/-! Uniform integral choices for the search in §4.2.
The cycle threshold t is taken to be a multiple of m². This ensures that
the cut size e fits into the continuation allowance without rounding. -/

namespace Jackson.Search

structure Numbers (n b k e t q d L m : ℕ) : Prop where
  exit : q < k
  floor : 10 * t + q ≤ k
  rich : 8 * t + d ≤ q
  goal : n * (k - d) ≤ k
  bound : ∀ g, L * g ≤ 9 * k → g ≤ t
  scale : 2 ≤ m
  large : 2 * m ≤ t
  positive : 4 * t < q
  est : ∀ N, t ≤ m * N → N ≤ 3 * k → ∀ w, m * w ≤ N →
    ∃ h u : ℕ, h + 1 < N ∧ N ≤ b * e ∧ h + 1 + 2 * e + w ≤ 6 * t ∧
      u < h ∧ N < m * (u + 1) ∧ L * (w + 2 * e + u + 1) ≤ h ∧
      L * (w + 2 * e + h + 1) + h ≤ N

private theorem interval {L m e t N w : ℕ} (pos : 1 ≤ L) (big : m = 32 * L * L)
    (ep : 0 < e) (entry : m * e ≤ N) (cap : N ≤ 4 * L * t) (small : m * w ≤ N) :
    ∃ h u : ℕ, h + 1 < N ∧ h + 1 + 2 * e + w ≤ 6 * t ∧ u < h ∧
      N < m * (u + 1) ∧ L * (w + 2 * e + u + 1) ≤ h ∧
      L * (w + 2 * e + h + 1) + h ≤ N := by
  have lp : 0 < L := pos
  have mp : 0 < m := by rw [big]; exact Nat.mul_pos (Nat.mul_pos (by decide) lp) lp
  have dp : 0 < 4 * L := Nat.mul_pos (by decide) lp
  let u := N / m
  let h := N / (4 * L)
  have eu : e ≤ u := (Nat.le_div_iff_mul_le mp).mpr (by rwa [Nat.mul_comm])
  have wu : w ≤ u := (Nat.le_div_iff_mul_le mp).mpr (by rwa [Nat.mul_comm])
  have ceil : N < m * (u + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self _)
  have paid : L * (w + 2 * e + u + 1) ≤ h := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    calc
      _ ≤ L * (8 * u) * (4 * L) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = m * u := by rw [big]; ring
      _ ≤ N := Nat.mul_div_le N m
  have cheap := (Nat.le_mul_of_pos_left _ lp).trans paid
  have allowed : 4 * L * h ≤ N := Nat.mul_div_le N (4 * L)
  have ht := Nat.le_of_mul_le_mul_left (allowed.trans cap) dp
  have lh := Nat.le_mul_of_pos_left h lp
  have four : L * h + L * h + L * h + L * h ≤ N := by
    rw [show L * h + L * h + L * h + L * h = 4 * L * h by ring]
    exact allowed
  have base : L * (w + 2 * e + 1) ≤ h :=
    (Nat.mul_le_mul_left L (show w + 2 * e + 1 ≤ w + 2 * e + u + 1 by omega)).trans paid
  refine ⟨h, u, by omega, by omega, by omega, ceil, paid, ?_⟩
  rw [show L * (w + 2 * e + h + 1) = L * (w + 2 * e + 1) + L * h by ring]
  omega

private theorem at_scale {n a L m k e t : ℕ}
    (hn : 100 ≤ n) (ha : a = 100 * n) (hl : L = 20 * a) (hm : m = 32 * L * L)
    (ht : t = m * m * e) (ep : 0 < e) (low : a * t ≤ k) (high : k ≤ 2 * a * t) :
    Numbers n (6 * a * m * m) k e t (k - 10 * t) (k - 20 * t) L m := by
  have ap : 100 ≤ a := by omega
  have lp : 0 < L := by omega
  have scale : 2 ≤ m := by
    have := Nat.le_mul_of_pos_right (32 * L) lp
    omega
  have large : 2 * m ≤ t := by
    rw [ht]
    exact (Nat.mul_le_mul_right m scale).trans (Nat.le_mul_of_pos_right _ ep)
  have room := (Nat.mul_le_mul_right t ap).trans low
  refine ⟨by omega, by omega, by omega, ?_, ?_, scale, large, by omega, ?_⟩
  · rw [show k - (k - 20 * t) = 20 * t by omega]
    calc
      _ = (20 * n) * t := by ring
      _ ≤ a * t := Nat.mul_le_mul_right _ (by omega)
      _ ≤ k := low
  · intro g bound
    have ample : 9 * k ≤ L * t := by
      apply (Nat.mul_le_mul_left 9 high).trans
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (bound.trans ample) lp
  intro N threshold limit w small
  have entry : m * e ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
    rwa [← Nat.mul_assoc, ← ht]
  have top : N ≤ 3 * (2 * a * t) := limit.trans (Nat.mul_le_mul_left _ high)
  have cap : N ≤ 4 * L * t := by
    apply top.trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨h, u, hh, cost, cut, ceil, first, last⟩ := interval lp hm ep entry cap small
  refine ⟨h, u, hh, ?_, cost, cut, ceil, first, last⟩
  apply top.trans
  rw [ht]
  exact le_of_eq (by ring)

/-- Choose the ratio b before the lower bound on the cut size is given.
All the remaining parameters work simultaneously for every large k. -/
theorem numbers (n : ℕ) (hn : 100 ≤ n) :
    ∃ b : ℕ, 0 < b ∧ ∀ e₀, ∃ k₀, ∀ k ≥ k₀, ∃ e ≥ e₀, ∃ t q d L m,
      Numbers n b k e t q d L m := by
  let a := 100 * n
  let L := 20 * a
  let m := 32 * L * L
  let den := a * m * m
  have ap : 0 < a := by dsimp [a]; omega
  have lp : 0 < L := by dsimp [L]; omega
  have mp : 0 < m := Nat.mul_pos (Nat.mul_pos (by decide) lp) lp
  have dp : 0 < den := Nat.mul_pos (Nat.mul_pos ap mp) mp
  refine ⟨6 * a * m * m, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ap) mp) mp, ?_⟩
  intro e₀
  refine ⟨(e₀ + 1) * den, ?_⟩
  intro k hk
  let e := k / den
  have ge : e₀ + 1 ≤ e := (Nat.le_div_iff_mul_le dp).mpr hk
  have low : a * (m * m * e) ≤ k := by
    rw [show a * (m * m * e) = den * e by dsimp [den]; ring]
    exact Nat.mul_div_le k den
  have high : k ≤ 2 * a * (m * m * e) := by
    calc
      k ≤ (e + 1) * den := ((Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)).le
      _ ≤ (2 * e) * den := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp [den]; ring
  exact ⟨e, by omega, _, _, _, _, _, at_scale hn rfl rfl rfl rfl (by omega) low high⟩

end Jackson.Search
