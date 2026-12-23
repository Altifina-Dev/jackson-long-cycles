import Jackson.ExactGridClasses

/-! The translated class construction on pages 17–18. Every column
is an auxiliary cycle and its first row is active. The grid type is
the one used for routing along the original path. -/

namespace Jackson.Substitution

open Finset
open scoped Classical

variable {m n k a b : ℕ} {G : Fin m → Fin m → Prop} {A : Fin m → Prop}

def classCost (k c : ℕ) := c*((k+1)*(k+2)+k*2^k)

/-- Find k+1 well-separated tuples in one translation class.
The parameter c is the reciprocal of the tuple density. -/
theorem repeated_class {c : ℕ} (T : Finset (Sample k m))
    (many : m^(k+1) ≤ c*T.card) (big : (2*classCost k c+1)^2 ≤ m) :
    ∃ W ⊆ T, k < W.card ∧ (∀ f ∈ W, ¬ tooClose f) ∧
      ∀ f ∈ W, ∀ g ∈ W, translationClass f = translationClass g := by
  let U := T.filter (fun f => ¬tooClose f)
  have root : 2*classCost k c+1 ≤ m.sqrt := Nat.le_sqrt'.mpr big
  have room : classCost k c * (m.sqrt+1) < m := by
    have mul := Nat.mul_le_mul_right (m.sqrt+1) root
    nlinarith only [mul, Nat.sqrt_le m]
  have ample : Fintype.card (ClassCode k m)*k < U.card := by
    by_contra! h
    rw [code_count] at h
    have split : (T.filter tooClose).card + U.card = T.card :=
      card_filter_add_card_filter_not tooClose
    have total := Nat.add_le_add (discarded_count T) h
    rw [split] at total
    have mp : 0 < m := Nat.zero_lt_of_lt room
    apply (Nat.mul_lt_mul_of_pos_left room (show 0 < m^k from Nat.pow_pos mp)).not_ge
    calc
      _ = m^(k+1) := (pow_succ _ _).symm
      _ ≤ c*T.card := many
      _ ≤ _ := Nat.mul_le_mul_left _ total
      _ = m^k * (classCost k c * (m.sqrt+1)) := by unfold classCost; ring
  obtain ⟨code, W, sub, count, same⟩ :=
    repeated_pattern U (fun f key => translationClass f = key) (fun _ _ => ⟨_, rfl⟩) ample
  exact ⟨W, sub.trans (filter_subset _ _), count, fun _ hw => (mem_filter.mp (sub hw)).2,
    fun f hf g hg => (same f hf).trans (same g hg).symm⟩

/-- Shift of each column relative to the first, strictly less than √m. -/
def Translated (R : Grid G k) : Prop :=
  ∃ off : Fin (k+1) → ℕ, StrictMono off ∧ off 0 = 0 ∧
    (∀ a, off a * off a < m) ∧
    ∀ i a, (R.pos i a).val = (R.pos i 0).val + off a

theorem grid_of_class {W : Finset (Sample k m)}
    (sub : W ⊆ cycleTuples G A k) (count : k < W.card)
    (safe : ∀ f ∈ W, ¬ tooClose f)
    (same : ∀ f ∈ W, ∀ g ∈ W, translationClass f = translationClass g) :
    ∃ R : Grid G k, (∀ a, A (R.pos 0 a)) ∧ Translated R := by
  let first := fun f : Sample k m => f 0
  let F := W.image first
  have inj : Set.InjOn first ↑W := by
    intro f hf g hg he
    change f 0 = g 0 at he
    funext i
    have diff := (classes_equal.mp (same f hf g hg)).2 i
    rw [he] at diff
    exact Fin.ext (Nat.add_right_cancel diff)
  have size : k < F.card := by unfold F; rwa [card_image_iff.mpr inj]
  let col (a : Fin (k+1)) := F.orderEmbOfFin rfl ⟨a.val, by omega⟩
  have strict : StrictMono col := by
    intro a b lt
    exact (F.orderEmbOfFin rfl).strictMono (show (⟨a.val, by omega⟩ : Fin F.card) <
      ⟨b.val, by omega⟩ from lt)
  have pick : ∀ a, ∃ t ∈ W, t 0 = col a := by
    intro a
    exact mem_image.mp (show col a ∈ W.image first from F.orderEmbOfFin_mem rfl _)
  choose t mem head using pick
  let off := fun a => (col a).val - (col 0).val
  have base (a) : (col 0).val ≤ (col a).val := strict.monotone (Fin.zero_le a)
  have rising : StrictMono off := by
    intro a b lt
    have ab : (col a).val < (col b).val := strict lt
    have := base a
    unfold off
    omega
  have width (a) : off a * off a < m := by
    have eq := (classes_equal.mp (same _ (mem 0) _ (mem a))).1
    rw [head, head] at eq
    have bound := bucket_width (by have := (col a).isLt; omega)
      (Nat.add_le_add_right (base a) 1) eq
    simpa [off] using bound
  have coord (i a) : (t a i).val = (t 0 i).val + off a := by
    have eq := (classes_equal.mp (same _ (mem a) _ (mem 0))).2 i
    rw [head, head] at eq
    have := base a
    unfold off
    omega
  have sep (i j) (ne : i ≠ j) (le : (t 0 i).val ≤ (t 0 j).val) :
      ∀ a b, t a i < t b j := by
    have gap : (t 0 i).val + m.sqrt < (t 0 j).val := by
      by_contra! low
      exact safe _ (mem 0) ⟨j, i, ne.symm, le, by omega⟩
    intro a b
    have bound := Nat.le_sqrt.mpr (width a).le
    change (t a i).val < (t b j).val
    rw [coord i a, coord j b]
    omega
  have ordered (i) : StrictMono (fun a => t a i) := by
    intro a b lt
    change (t a i).val < (t b i).val
    rw [coord i a, coord i b]
    exact Nat.add_lt_add_left (rising lt) _
  refine ⟨⟨fun i a => t a i, ordered, ?_, ?_⟩, ?_, off, rising, Nat.sub_self _, width, coord⟩
  · intro i j ne
    exact (le_total (t 0 i).val (t 0 j).val).imp (sep _ _ ne) (sep _ _ ne.symm)
  · exact fun i a => (mem_filter.mp (sub (mem a))).2.2.2 i
  exact fun a => (mem_filter.mp (sub (mem a))).2.2.1

def gridThreshold (s : ℕ) :=
  s + ∑ k ∈ range s, (2*classCost k (tupleFactor s (k+1))+1)^2

/-- The ordered substitution grid from the manuscript's subset count.
The chosen length j is at least two and at most s. -/
theorem grid_from_subsets (le : a ≤ b) (loop : ∀ x, ¬ G x x)
    (miss : ∀ x, b * (univ.filter (fun y => ¬ G x y)).card ≤ a*m)
    (gap : 2*(n+1)*a^n < b^n) (size : gridThreshold (n+1) ≤ m)
    (rank : Fin m → ℕ) (down : ∀ x y, G x y → ¬ A x → rank y < rank x) :
    ∃ k ≤ n, 1 ≤ k ∧ ∃ R : Grid G k, (∀ a, A (R.pos 0 a)) ∧ Translated R := by
  unfold gridThreshold at size
  obtain ⟨k, hk, pos, many⟩ := many_tuples le loop miss gap (by omega) rank down
  have bound : (2*classCost k (tupleFactor (n+1) (k+1))+1)^2 ≤ m := by
    have sum := single_le_sum (f := fun i => (2*classCost i (tupleFactor (n+1) (i+1))+1)^2)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show k < n+1 by omega))
    omega
  obtain ⟨_, sub, count, safe, same⟩ := repeated_class _ many bound
  exact ⟨k, hk, pos, grid_of_class sub count safe same⟩

/-- Every fixed positive lower density admits a uniform s and threshold. -/
theorem active_grid (b : ℕ) (hb : 0 < b) :
    ∃ n M, ∀ m ≥ M, ∀ (G : Fin m → Fin m → Prop) (A : Fin m → Prop) (rank : Fin m → ℕ),
      (∀ x, ¬ G x x) → (∀ x, m ≤ b * (univ.filter (G x)).card) →
      (∀ x y, G x y → ¬ A x → rank y < rank x) →
      ∃ k ≤ n, 1 ≤ k ∧ ∃ R : Grid G k, (∀ a, A (R.pos 0 a)) ∧ Translated R := by
  obtain ⟨n, est⟩ := sample_size b hb
  have gap : 2*(n+1)*(b-1)^n < b^n := by
    have h := est b (b-1) (by omega) (by rw [show b-(b-1) = 1 by omega, mul_one])
    have : 0 < b^n := Nat.pow_pos hb
    rw [show 4*(n+1)*(b-1)^n = 2*(2*(n+1)*(b-1)^n) by ring] at h
    omega
  refine ⟨n, gridThreshold (n+1), ?_⟩
  intro m hm G A rank loop deg down
  apply grid_from_subsets (Nat.sub_le b 1) loop _ gap hm rank down
  intro x
  have add := card_filter_add_card_filter_not (s := univ) (G x)
  rw [card_univ, Fintype.card_fin] at add
  have mul := congrArg (b * ·) add
  rw [mul_add] at mul
  have := deg x
  rw [Nat.sub_mul, one_mul]
  omega

/-- Transition on selected positions, with both indices starting at zero. -/
def selectedNext (π : Fin (k+1) → Fin (k+1)) (v : Fin (k+1) × Fin (k+1)) :=
  if v.2.val < k then (next v.1, next v.2) else (π (next v.1), 0)

theorem three_columns (π : Fin 3 → Fin 3) :
    selectedNext π (0,0) = (1,1) ∧ selectedNext π (1,1) = (2,2) ∧
    selectedNext π (2,2) = (π 0,0) := by
  exact ⟨rfl, rfl, rfl⟩

theorem column_return (π : Fin (k+1) → Fin (k+1)) (i : Fin (k+1)) :
    (∀ j, 0 < j → j ≤ k → ((selectedNext π)^[j] (i,0)).2 ≠ 0) ∧
      (selectedNext π)^[k+1] (i,0) = (π i,0) := by
  have visit (j : ℕ) (hj : j ≤ k) :
      (selectedNext π)^[j] (i,0) = (next^[j] i, ⟨j, by omega⟩) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      simp only [selectedNext, next, show j < k by omega, ↓reduceIte, ↓reduceDIte]
  constructor
  · intro j pos le
    rw [visit j le]
    exact fun eq => pos.ne' (congrArg Fin.val eq)
  rw [Function.iterate_succ_apply', visit k le_rfl]
  simp only [selectedNext, lt_self_iff_false, ↓reduceIte, ← Function.iterate_succ_apply',
    next_cycle]

end Jackson.Substitution
