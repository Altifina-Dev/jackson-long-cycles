import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Order.Interval.Finset.Nat

/-!
The circle count in Section 3 of the Jackson manuscript.
Number the real positions from zero. Rotate the circle so the shared place
is zero. Path position i then lies at a + i.
-/

namespace Jackson.Circle

open Finset

/-- One step forward on the circle with positions in `range n`. -/
def step (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

/-- The union of the first h positive translates of B. -/
def shifts (n : ℕ) (B : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | h + 1 => (B ∪ shifts n B h).image (step n)

variable {n h k i j z : ℕ}

section Growth

variable {B E S : Finset ℕ}

theorem step_lt (hi : i < n) : step n i < n := by
  unfold step
  split <;> omega

theorem step_inj (hi : i < n) (hj : j < n) (he : step n i = step n j) : i = j := by
  unfold step at he
  split at he <;> split at he <;> omega

theorem shifts_sub (hB : B ⊆ range n) (h : ℕ) : shifts n B h ⊆ range n := by
  induction h with
  | zero => simp [shifts]
  | succ h ih =>
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (step_lt (mem_range.mp ((union_subset hB ih) hj)))

theorem shifts_card (hB : B ⊆ range n) (h : ℕ) :
    (shifts n B (h + 1)).card = (B ∪ shifts n B h).card := by
  rw [shifts, card_image_iff]
  have hsub := union_subset hB (shifts_sub hB h)
  exact fun _ hi _ hj => step_inj (mem_range.mp (hsub hi)) (mem_range.mp (hsub hj))

theorem shifts_next (hi : i ∈ B ∨ i ∈ shifts n B h) :
    step n i ∈ shifts n B (h + 1) :=
  mem_image_of_mem _ (mem_union.mpr hi)

theorem shifts_mono (h : ℕ) : shifts n B h ⊆ shifts n B (h + 1) := by
  induction h with
  | zero => simp [shifts]
  | succ h ih =>
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact shifts_next ((mem_union.mp hj).imp_right (@ih j))

theorem shifts_incl (hle : k ≤ h) : shifts n B k ⊆ shifts n B h := by
  induction hle with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih (shifts_mono _)

/-- Every nonempty set closed under one step covers the whole circle. -/
theorem step_closed (hS : S ⊆ range n) (hne : S.Nonempty)
    (hstep : ∀ i ∈ S, step n i ∈ S) : range n ⊆ S := by
  have move (i : ℕ) (hi : i ∈ S) (k : ℕ) (hk : i + k < n) : i + k ∈ S := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have h := hstep _ (ih (by omega))
      rwa [step, ite_eq_left (by omega)] at h
  obtain ⟨i, hi⟩ := hne
  have hin := mem_range.mp (hS hi)
  have last : n - 1 ∈ S := by
    have := move i hi (n - 1 - i) (by omega)
    rwa [show i + (n - 1 - i) = n - 1 by omega] at this
  have first := hstep _ last
  rw [step, ite_eq_right (by omega)] at first
  intro j hj
  simpa using move 0 first j (by simpa using hj)

/-- The positive forward distance is at most h, with a full lap for equality. -/
theorem shifts_distance (hB : B ⊆ range n) (hj : j ∈ shifts n B h) :
    ∃ i ∈ B, (i < j ∧ j ≤ i + h) ∨ (j ≤ i ∧ j + n ≤ i + h) := by
  induction h generalizing j with
  | zero => simp [shifts] at hj
  | succ h ih =>
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hkn := mem_range.mp ((union_subset hB (shifts_sub hB h)) hk)
    rcases mem_union.mp hk with hb | hs
    · refine ⟨k, hb, ?_⟩
      unfold step
      split <;> omega
    · obtain ⟨i, hi, hdist⟩ := ih hs
      refine ⟨i, hi, ?_⟩
      unfold step
      split <;> omega

theorem shifts_nonempty (hne : B.Nonempty) (hh : 0 < h) : (shifts n B h).Nonempty := by
  obtain ⟨i, hi⟩ := hne
  obtain _ | l := h
  · omega
  · exact ⟨_, shifts_next (.inl hi)⟩

theorem shifts_gain (hB : B ⊆ range n) (hne : B.Nonempty)
    (hp : ¬ range n ⊆ shifts n B (h + 1)) :
    (shifts n B h).card < (shifts n B (h + 1)).card := by
  apply card_lt_card
  refine ⟨shifts_mono h, fun hrev => hp ?_⟩
  apply step_closed (shifts_sub hB _) (shifts_nonempty hne (by omega))
  exact fun _ hi => shifts_next (.inr (hrev hi))

theorem shifts_growth (hB : B ⊆ range n) (hne : B.Nonempty)
    (hp : ¬ range n ⊆ shifts n B h) (hle : k ≤ h) :
    (shifts n B k).card + h ≤ (shifts n B h).card + k := by
  induction hle with
  | refl => exact le_rfl
  | step hle ih =>
    have := ih (fun hs => hp (Subset.trans hs (shifts_mono _)))
    have := shifts_gain hB hne hp
    simp only [Nat.succ_eq_add_one]
    omega

theorem shifts_lower (hB : B ⊆ range n) (hne : B.Nonempty)
    (hp : ¬ range n ⊆ shifts n B h) (hh : 0 < h) :
    B.card + h ≤ (shifts n B h).card + 1 := by
  have low := shifts_growth hB hne hp (show 1 ≤ h from hh)
  rwa [shifts_card hB 0, shifts, union_empty] at low

theorem shifts_proper (hE : E ⊆ range n) (hne : E.Nonempty)
    (hd : Disjoint (shifts n B h) E) : ¬ range n ⊆ shifts n B h := by
  obtain ⟨j, hj⟩ := hne
  exact fun hs => disjoint_left.mp hd (hs (hE hj)) hj

theorem shifts_upper (hB : B ⊆ range n) (hE : E ⊆ range n)
    (hd : Disjoint (shifts n B h) E) : (shifts n B h).card + E.card ≤ n := by
  have := card_le_card (union_subset (shifts_sub hB h) hE)
  rwa [card_union_of_disjoint hd, card_range] at this

theorem shifts_count (hB : B ⊆ range n) (hE : E ⊆ range n)
    (hb : B.Nonempty) (he : E.Nonempty)
    (hd : Disjoint (shifts n B h) E) (hh : 0 < h) : B.card + E.card + h ≤ n + 1 := by
  have := shifts_lower hB hb (shifts_proper hE he hd) hh
  have := shifts_upper hB hE hd
  omega

end Growth

/-- Parameters of the deleted path, with N the cycle bound. -/
structure Frame where
  m : ℕ
  a : ℕ
  b : ℕ
  n : ℕ
  N : ℕ
  hm : 0 < m
  ha : 0 < a
  hb : 0 < b
  size : n + 1 = m + a + b
  test : n ≤ N

/-- Contacts and old charges at one vertex off the deleted path. -/
structure Contacts (P : Frame) where
  I : Finset ℕ
  J : Finset ℕ
  α : ℕ
  β : ℕ
  hin : I ⊆ range P.m
  hout : J ⊆ range P.m
  ha : α ≤ P.a
  hb : β ≤ P.b
  oriented : Disjoint I J

variable {P : Frame}

def back (n i : ℕ) : ℕ := if i = 0 then 0 else n - i

namespace Contacts

def B (x : Contacts P) : Finset ℕ := x.I.image (P.a + ·) ∪ range x.α

def E (x : Contacts P) : Finset ℕ := x.J.image (P.a + ·) ∪ (range x.β).image (back P.n)

variable (x : Contacts P)

theorem mem_B {z : ℕ} : z ∈ x.B ↔ (∃ i ∈ x.I, P.a + i = z) ∨ z < x.α := by
  simp only [B, mem_union, mem_image, mem_range]

theorem mem_E {z : ℕ} : z ∈ x.E ↔
    (∃ i ∈ x.J, P.a + i = z) ∨ ∃ t < x.β, back P.n t = z := by
  simp only [E, mem_union, mem_image, mem_range]

theorem B_sub : x.B ⊆ range P.n := by
  have := P.size
  have := P.hb
  have := x.ha
  intro z hz
  apply mem_range.mpr
  rcases x.mem_B.mp hz with ⟨i, hi, rfl⟩ | h
  · have := mem_range.mp (x.hin hi)
    omega
  · omega

theorem E_sub : x.E ⊆ range P.n := by
  have := P.size
  have := P.hm
  have := P.ha
  have := P.hb
  intro z hz
  apply mem_range.mpr
  rcases x.mem_E.mp hz with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
  · have := mem_range.mp (x.hout hi)
    omega
  · unfold back
    split <;> omega

theorem B_card : x.B.card = x.I.card + x.α := by
  have hd : Disjoint (x.I.image (P.a + ·)) (range x.α) := by
    refine disjoint_left.mpr ?_
    intro z hz hr
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    have := mem_range.mp hr
    have := x.ha
    omega
  rw [B, card_union_of_disjoint hd,
    card_image_of_injective _ (show Function.Injective (P.a + ·) from fun _ _ he =>
      Nat.add_left_cancel he),
    card_range]

theorem E_card : x.E.card = x.J.card + x.β := by
  have := P.size
  have := P.hm
  have := P.ha
  have := x.hb
  have hd : Disjoint (x.J.image (P.a + ·)) ((range x.β).image (back P.n)) := by
    refine disjoint_left.mpr ?_
    intro z hz hr
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨t, ht, he⟩ := mem_image.mp hr
    have := mem_range.mp ht
    have := mem_range.mp (x.hout hi)
    unfold back at he
    split at he <;> omega
  have hc : ((range x.β).image (back P.n)).card = (range x.β).card := by
    apply card_image_iff.mpr
    intro i hi j hj he
    have := mem_range.mp hi
    have := mem_range.mp hj
    unfold back at he
    split at he <;> split at he <;> omega
  rw [E, card_union_of_disjoint hd,
    card_image_of_injective _ (show Function.Injective (P.a + ·) from fun _ _ he =>
      Nat.add_left_cancel he),
    hc, card_range]

theorem common_zero (hz : z ∈ x.B) (he : z ∈ x.E) : z = 0 := by
  have := P.size
  have := P.ha
  have := x.ha
  have := x.hb
  rcases x.mem_B.mp hz with ⟨i, hi, rfl⟩ | hα
  · have := mem_range.mp (x.hin hi)
    rcases x.mem_E.mp he with ⟨j, hj, hj'⟩ | ⟨t, ht, ht'⟩
    · have hji : j = i := by omega
      exact False.elim (disjoint_left.mp x.oriented (hji ▸ hi) hj)
    · unfold back at ht'
      split at ht' <;> omega
  · rcases x.mem_E.mp he with ⟨j, hj, hj'⟩ | ⟨t, ht, ht'⟩
    · omega
    · unfold back at ht'
      split at ht' <;> omega

end Contacts

/-- Each hypothesis is a direct length comparison for a path of order s
from x to y off P. The last three exclude insertions that keep all of P. -/
structure Extensions (x y : Contacts P) (s : ℕ) : Prop where
  cycle : ∀ i ∈ x.I, ∀ j ∈ y.J, j ≤ i → s + (i + 1 - j) ≤ P.N
  both : ∀ i ∈ x.I, ∀ j ∈ y.J, i < j →
    P.a + (i + 1) + s + (P.m - j) + P.b ≤ P.N + 1
  left : ∀ i ∈ x.I, 0 < y.β → P.a + (i + 1) + s + y.β ≤ P.N + 1
  right : ∀ j ∈ y.J, 0 < x.α → x.α + s + (P.m - j) + P.b ≤ P.N + 1
  old : 0 < x.α → 0 < y.β → x.α + s + y.β ≤ P.N + 1
  insert : ∀ i ∈ x.I, i + 1 ∉ y.J
  append : ∀ i ∈ x.I, i + 1 = P.m → y.β ≠ P.b
  prepend : 0 ∈ y.J → x.α ≠ P.a

def gap (P : Frame) (s : ℕ) : ℕ := max 1 (s - (P.N - P.n))

variable {x y : Contacts P} {s : ℕ}

theorem gap_pos : 0 < gap P s := by unfold gap; omega

/-- The gap lower bound before counting the translates. -/
theorem Extensions.separated (H : Extensions x y s) (hi : i ∈ x.B) (hj : j ∈ y.E) :
    (i < j → i + gap P s < j) ∧ (j ≤ i → i + gap P s < j + P.n) := by
  have := P.size
  have := P.test
  have := P.ha
  have := P.hb
  have := P.hm
  have := x.ha
  have := y.hb
  unfold gap
  rcases x.mem_B.mp hi with ⟨u, hu, rfl⟩ | hα
  · have := mem_range.mp (x.hin hu)
    rcases y.mem_E.mp hj with ⟨v, hv, rfl⟩ | ⟨t, ht, rfl⟩
    · have := mem_range.mp (y.hout hv)
      have hne : u + 1 ≠ v := fun he => H.insert u hu (he.symm ▸ hv)
      by_cases huv : u < v
      · have := H.both u hu v hv huv
        omega
      · have := H.cycle u hu v hv (by omega)
        omega
    · have := H.left u hu (by omega)
      have := H.append u hu
      unfold back
      split <;> omega
  · rcases y.mem_E.mp hj with ⟨v, hv, rfl⟩ | ⟨t, ht, rfl⟩
    · have := mem_range.mp (y.hout hv)
      have := H.right v hv (by omega)
      have hpre : v = 0 → x.α ≠ P.a := fun he => H.prepend (he ▸ hv)
      omega
    · have := H.old (by omega) (by omega)
      unfold back
      split <;> omega

theorem Extensions.gaps (H : Extensions x y s) :
    Disjoint (shifts P.n x.B (gap P s)) y.E := by
  refine disjoint_left.mpr ?_
  intro j hj hE
  obtain ⟨i, hi, hd⟩ := shifts_distance x.B_sub hj
  have := H.separated hi hE
  omega

/-- The path test with the actual contacts charged to both endpoints. -/
theorem Extensions.increased_test (H : Extensions x y s)
    (hx : 0 < x.α + x.I.card) (hy : 0 < y.β + y.J.card) :
    x.α + x.I.card + s + (y.β + y.J.card) ≤ P.N + 1 := by
  have := x.B_card
  have := y.E_card
  have hc := shifts_count x.B_sub y.E_sub (card_pos.mp (by omega))
    (card_pos.mp (by omega)) H.gaps gap_pos
  have := P.test
  unfold gap at hc
  omega

end Jackson.Circle
