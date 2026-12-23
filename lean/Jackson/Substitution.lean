import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A dense auxiliary graph on an ordered set contains a square array
of cycles with the same order within every row. Sample a tuple and
translate it by a fixed number of offsets. A union bound controls
spacing and the absence of an outgoing arc. Pigeonholing the choices
of outgoing arcs makes the same cycle work in many columns.
-/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {m n k L d : ℕ}

omit [Fintype A] in
theorem count_fibres [DecidableEq B] (U : Finset A) (f : A → B) (k : ℕ)
    (bound : ∀ b, (U.filter (fun x => f x = b)).card ≤ k) :
    U.card ≤ Fintype.card B * k := by
  have h := sum_le_sum (s := (univ : Finset B)) (fun b _ => bound b)
  rw [sum_card_fiberwise_eq_card_filter U univ f, sum_const_nat (fun _ _ => rfl)] at h
  simpa using h

theorem union_count (P : A → B → Prop) [DecidablePred (fun a => ∃ b, P a b)] (k : ℕ)
    (bound : ∀ b, (univ.filter (fun a => P a b)).card ≤ k) :
    (univ.filter (fun a => ∃ b, P a b)).card ≤ Fintype.card B * k := by
  let T (b : B) := univ.filter (fun a => P a b)
  have he : (univ.filter (fun a => ∃ b, P a b)) = univ.biUnion T := by
    ext a
    simp [T]
  rw [he]
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s := univ) (fun b _ => bound b)
  rw [sum_const_nat (fun _ _ => rfl), card_univ] at h
  exact h

abbrev Sample (n m : ℕ) := Fin (n + 1) → Fin m

def erase (i : Fin (n+1)) (f : Sample n m) : Fin n → Fin m :=
  fun j => f (i.succAbove j)

theorem sample_ext {i : Fin (n + 1)} {f g : Sample n m}
    (hi : f i = g i) (h : erase i f = erase i g) : f = g := by
  funext j
  by_cases he : j = i
  · exact he.symm ▸ hi
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
    exact congrFun h k

/-- Bad events that constrain one coordinate after all others are fixed. -/
theorem one_coordinate (U : Finset (Sample n m)) (i : Fin (n+1)) (k : ℕ)
    (enc : Sample n m → ℕ)
    (small : ∀ f ∈ U, enc f < k)
    (inj : ∀ f ∈ U, ∀ g ∈ U, erase i f = erase i g → enc f = enc g → f i = g i) :
    U.card ≤ m^n * k := by
  rw [← show Fintype.card (Fin n → Fin m) = m^n by rw [Fintype.card_fun]; simp]
  apply count_fibres U (erase i)
  intro b
  let W := U.filter (fun f => erase i f = b)
  have h : Set.InjOn enc ↑W := by
    intro f hf g hg he
    obtain ⟨hf, hfb⟩ := mem_filter.mp hf
    obtain ⟨hg, hgb⟩ := mem_filter.mp hg
    have hh := hfb.trans hgb.symm
    exact sample_ext (inj f hf g hg hh he) hh
  have hm : W.image enc ⊆ range k := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (small f (mem_filter.mp hf).1)
  have := card_le_card hm
  rwa [card_image_iff.mpr h, card_range] at this

def crowded (L : ℕ) (f : Sample n m) (i j : Fin (n+1)) : Prop :=
  i ≠ j ∧ (f j).val ≤ (f i).val ∧ (f i).val < (f j).val + L

def cramped (L : ℕ) (f : Sample n m) (i : Fin (n+1)) : Prop :=
  m < (f i).val + L ∨ ∃ j, crowded L f i j

theorem unsafe_count (i : Fin (n+1)) :
    (univ.filter (fun f : Sample n m => cramped L f i)).card ≤
      m^n * L + (n+1) * (m^n * L) := by
  have h₁ : (univ.filter (fun f : Sample n m => m < (f i).val + L)).card ≤ m^n * L := by
    apply one_coordinate _ i _ (fun f => m - (f i).val)
    · intro f hf
      have := (mem_filter.mp hf).2
      omega
    · intro f _ g _ _ he
      exact Fin.ext (by omega)
  have h₂ := union_count (fun f : Sample n m => crowded L f i) (m^n * L) (by
    intro j
    apply one_coordinate _ i _ (fun f => (f i).val - (f j).val)
    · intro f hf
      obtain ⟨_, _, _⟩ := (mem_filter.mp hf).2
      omega
    · intro f hf g hg he hdiff
      obtain ⟨hne, _, _⟩ := (mem_filter.mp hf).2
      obtain ⟨_, _, _⟩ := (mem_filter.mp hg).2
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hne.symm
      have hj : f j = g j := by rw [← hb]; exact congrFun he b
      exact Fin.ext (by omega))
  rw [Fintype.card_fin] at h₂
  apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))
  apply card_le_card
  intro f hf
  obtain ⟨hf, hh⟩ := mem_filter.mp hf
  rcases hh with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hf, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hf, h⟩)

def dead (G : Fin m → Fin m → Prop) (f : Sample n m) (i : Fin (n+1)) : Prop :=
  ∀ j, ¬ G (f i) (f j)

theorem dead_count (G : Fin m → Fin m → Prop) (i : Fin (n+1))
    (miss : ∀ x, (univ.filter (fun y => ¬ G x y)).card ≤ d) :
    (univ.filter (fun f : Sample n m => dead G f i)).card ≤ m * d^n := by
  have hc : Fintype.card (Fin m) = m := Fintype.card_fin m
  let U := univ.filter (fun f : Sample n m => dead G f i)
  suffices U.card ≤ Fintype.card (Fin m) * d^n by rwa [hc] at this
  apply count_fibres U (fun f => f i)
  intro x
  let W := U.filter (fun f => f i = x)
  let Y := univ.filter (fun y => ¬ G x y)
  have inY (f : W) (j : Fin n) : erase i f.val j ∈ Y := by
    obtain ⟨hf, he⟩ := mem_filter.mp f.property
    apply mem_filter.mpr
    rw [← he]
    exact ⟨mem_univ _, (mem_filter.mp hf).2 _⟩
  let F : W → (Fin n → Y) := fun f j => ⟨_, inY f j⟩
  have hinj : Function.Injective F := by
    intro f g h
    apply Subtype.ext
    apply sample_ext (i := i)
    · exact (mem_filter.mp f.property).2.trans (mem_filter.mp g.property).2.symm
    · funext j
      exact congrArg Subtype.val (congrFun h j)
  have h := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_left (miss x) n)

theorem frequency (P : A → B → Prop) [Nonempty A]
    (h : ∀ b, Fintype.card A ≤ 2 * (univ.filter (fun a => P a b)).card) :
    ∃ a, Fintype.card B ≤ 2 * (univ.filter (P a)).card := by
  by_contra hn
  have hh (a : A) (_ha : a ∈ univ) : 2 * (univ.filter (P a)).card < Fintype.card B := by
    by_contra hl
    exact hn ⟨a, by omega⟩
  have hl := sum_lt_sum_of_nonempty univ_nonempty hh
  have hr := sum_le_sum (s := univ) (fun b _ => h b)
  have he : ∑ a, (univ.filter (P a)).card = ∑ b, (univ.filter (fun a => P a b)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [← mul_sum, he, sum_const_nat (fun _ _ => rfl), card_univ] at hl
  rw [← mul_sum, sum_const_nat (fun _ _ => rfl), card_univ, Nat.mul_comm] at hr
  exact hl.not_ge hr

def works (L : ℕ) (G : Fin m → Fin m → Prop) (f : Sample n m) : Prop :=
  (∀ i, ¬ cramped L f i) ∧ ∀ i, ∃ j, G (f i) (f j)

theorem half_good (G : Fin m → Fin m → Prop)
    (miss : ∀ x, (univ.filter (fun y => ¬ G x y)).card ≤ d)
    (density : 4*(n+1)*d^n ≤ m^n) (big : 4*(n+1)*(n+2)*L ≤ m) :
    Fintype.card (Sample n m) ≤ 2 * (univ.filter (works (n := n) L G)).card := by
  let U := univ.filter (works (n := n) L G)
  let W := univ.filter (fun f : Sample n m => ∃ i, cramped L f i)
  let Y := univ.filter (fun f : Sample n m => ∃ i, dead G f i)
  have hw : W.card ≤ (n+1) * (m^n*L + (n+1)*(m^n*L)) := by
    simpa using union_count (fun f : Sample n m => cramped L f) _ unsafe_count
  have hy : Y.card ≤ (n+1)*(m*d^n) := by
    simpa using union_count (fun f : Sample n m => dead G f) _ (fun i => dead_count G i miss)
  have hsub : univ ⊆ U ∪ (W ∪ Y) := by
    intro f hf
    by_cases hw' : ∃ i, cramped L f i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hf, hw'⟩))
    by_cases hy' : ∃ i, dead G f i
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hf, hy'⟩))
    refine mem_union_left _ (mem_filter.mpr ⟨hf, fun i h => hw' ⟨i, h⟩, ?_⟩)
    intro i
    by_contra h
    exact hy' ⟨i, fun j e => h ⟨j, e⟩⟩
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  have hun := card_union_le W Y
  rw [card_univ] at hu
  have cnt : Fintype.card (Sample n m) = m^n*m := by
    unfold Sample
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ]
  have hw' : 4*W.card ≤ m^n*m := by
    calc
      _ ≤ 4*((n+1)*(m^n*L + (n+1)*(m^n*L))) := Nat.mul_le_mul_left 4 hw
      _ = m^n*(4*(n+1)*(n+2)*L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ big
  have hy' : 4*Y.card ≤ m^n*m := by
    calc
      _ ≤ 4*((n+1)*(m*d^n)) := Nat.mul_le_mul_left 4 hy
      _ = (4*(n+1)*d^n)*m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ density
  change _ ≤ 2*U.card
  omega

theorem repeated_pattern [DecidableEq B] (U : Finset A) (P : A → B → Prop)
    (hits : ∀ a ∈ U, ∃ b, P a b) (many : Fintype.card B * k < U.card) :
    ∃ b, ∃ W ⊆ U, k < W.card ∧ ∀ a ∈ W, P a b := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b, _⟩ := hits a ha
  let f := fun a => if h : a ∈ U then (hits a h).choose else b
  by_contra hn
  apply many.not_ge
  apply count_fibres U f
  intro b'
  by_contra hl
  refine hn ⟨b', U.filter (fun a => f a = b'), filter_subset _ _, by omega, ?_⟩
  intro a ha
  obtain ⟨ha, he⟩ := mem_filter.mp ha
  rw [← he]
  simpa only [f, dite_eq_left ha] using (hits a ha).choose_spec

section Translate

variable [NeZero m]

def move (t : Fin L) (x : Fin m) : Fin m := x + ⟨t.val % m, Nat.mod_lt _ (NeZero.pos _)⟩

theorem move_val {t : Fin L} {x : Fin m} (h : x.val + L ≤ m) :
    (move t x).val = x.val + t.val := by
  rw [move, Fin.add_def]
  change (x.val + t.val % m) % m = _
  rw [Nat.mod_eq_of_lt (by omega : t.val < m), Nat.mod_eq_of_lt (by omega)]

theorem shifts_with_pattern (G : Fin m → Fin m → Prop)
    (miss : ∀ x, (univ.filter (fun y => ¬ G x y)).card ≤ d)
    (density : 4*(n+1)*d^n ≤ m^n) (big : 4*(n+1)*(n+2)*L ≤ m)
    (many : 2*((n+1)^(n+1)*n) < L) :
    ∃ (f : Sample n m) (φ : Fin (n+1) → Fin (n+1)) (W : Finset (Fin L)),
      n < W.card ∧ (∀ i, ¬ cramped L f i) ∧
      ∀ t ∈ W, ∀ i, G (move t (f i)) (move t (f (φ i))) := by
  let R (t : Fin L) := fun x y => G (move t x) (move t y)
  have miss' (t : Fin L) (x : Fin m) :
      (univ.filter (fun y => ¬ R t x y)).card ≤ d := by
    apply le_trans _ (miss (move t x))
    apply card_le_card_of_injOn (move t)
    · exact fun _ hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    · exact fun _ _ _ _ he => add_right_cancel he
  let good := fun f : Sample n m => fun t : Fin L => works L (R t) f
  obtain ⟨f, hf⟩ := frequency good (fun t => half_good (R t) (miss' t) density big)
  let U := univ.filter (good f)
  let P := fun t (φ : Fin (n+1) → Fin (n+1)) => ∀ i, R t (f i) (f (φ i))
  have hits (t) (ht : t ∈ U) : ∃ φ, P t φ := by
    have hg : works L (R t) f := (mem_filter.mp ht).2
    exact ⟨fun i => (hg.2 i).choose, fun i => (hg.2 i).choose_spec⟩
  have bound : Fintype.card (Fin (n+1) → Fin (n+1)) * n < U.card := by
    rw [Fintype.card_fun, Fintype.card_fin]
    change Fintype.card (Fin L) ≤ 2*U.card at hf
    rw [Fintype.card_fin] at hf
    omega
  obtain ⟨φ, W, sub, hW, arrows⟩ := repeated_pattern U P hits bound
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < W.card by omega)
  exact ⟨f, φ, W, hW, (mem_filter.mp (sub ht)).2.1, arrows⟩

end Translate

/-- Elementary Bernoulli bound without division or logarithms. -/
theorem one_block (b : ℕ) (h : d + k ≤ m) : d^b + b*k*d^(b-1) ≤ m^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_sub_one, pow_succ, pow_succ]
    cases b with
    | zero => simp; omega
    | succ b =>
      rw [Nat.succ_sub_one] at ih
      have h₁ := Nat.mul_le_mul_right d ih
      have h₂ := Nat.mul_le_mul_right k (Nat.pow_le_pow_left (by omega : d ≤ m) (b+1))
      have h₃ := Nat.mul_le_mul_left (m^(b+1)) h
      rw [pow_succ d b] at h₁ h₂ ⊢
      nlinarith only [h₁, h₂, h₃]

theorem square_bound (r : ℕ) (hr : 4 ≤ r) : r*r ≤ 2^r := by
  induction hr with
  | refl => decide
  | @step a h ih =>
    have ha : 4 ≤ a := h
    rw [Nat.succ_eq_add_one, pow_succ]
    nlinarith [Nat.mul_le_mul_right a ha]

theorem sample_size (b : ℕ) (hb : 0 < b) :
    ∃ n : ℕ, ∀ m d : ℕ, d ≤ m → m ≤ b * (m-d) → 4*(n+1)*d^n ≤ m^n := by
  let r := 4*b + 4
  refine ⟨b*r, ?_⟩
  intro m d hdm h
  have first : 2*d^b ≤ m^b := by
    have h₁ := one_block (d := d) (k := m-d) (m := m) b (by omega)
    have h₂ := Nat.mul_le_mul_right (d^(b-1)) (hdm.trans h)
    have he : d*d^(b-1) = d^b := by rw [← pow_succ', Nat.sub_add_cancel hb]
    rw [he] at h₂
    omega
  have coeff : 4*(b*r+1) ≤ 2^r := by
    apply le_trans _ (square_bound r (by unfold r; omega))
    unfold r
    nlinarith
  have := Nat.pow_le_pow_left first r
  rw [mul_pow, ← pow_mul, ← pow_mul] at this
  exact (Nat.mul_le_mul_right _ coeff).trans this

end Jackson.Substitution
