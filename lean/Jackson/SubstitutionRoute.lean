import Jackson.SubstitutionGrid
import Jackson.Regular

/-! Recovering the prescribed ends. Work with the indices of the old
path. The new route has ordinary steps on unselected positions. At a
selected position it jumps to the position after the next row in the
same column. Every row enters at its own beginning and returns to the
position after its own end. -/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {k n m i j u v : ℕ}

theorem next_val (i : Fin (k+1)) : (next i).val = (i.val+1) % (k+1) := by
  unfold next
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + 1 = k + 1 by omega, Nat.mod_self]
    rfl

theorem next_iterate (i : Fin (k+1)) (j : ℕ) :
    (next^[j] i).val = (i.val+j) % (k+1) := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    rw [Function.iterate_succ_apply', next_val, ih, Nat.mod_add_mod, Nat.add_assoc]

theorem next_cycle (i : Fin (k+1)) : next^[k+1] i = i := by
  apply Fin.ext
  rw [next_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem next_surj : Function.Surjective (next (k := k)) :=
  fun i => ⟨next^[k] i, by rw [← Function.iterate_succ_apply' next k i, next_cycle]⟩

/-- An ordered array of indices, all strictly before the old final vertex. -/
structure Array (n k : ℕ) where
  pos : Fin (k+1) → Fin (k+1) → ℕ
  bound : ∀ i j, pos i j + 1 < n
  row : ∀ i, StrictMono (pos i)
  separate : ∀ i j, i ≠ j →
    (∀ a b, pos i a < pos j b) ∨ (∀ a b, pos j a < pos i b)

namespace Array

variable (R : Array n k)

def last (k : ℕ) : Fin (k+1) := ⟨k, by omega⟩

def blank (z : ℕ) := ∀ i a, R.pos i a ≠ z

def outer (z : ℕ) := ∀ i, z ≤ R.pos i 0 ∨ R.pos i (last k) < z

inductive Arc : ℕ → ℕ → Prop
  | step (x : ℕ) (bound : x+1 < n) (free : R.blank x) : Arc x (x+1)
  | jump (i a : Fin (k+1)) : Arc (R.pos i a) (R.pos (next i) a+1)

theorem inj {i h a b} (he : R.pos i a = R.pos h b) : i = h ∧ a = b := by
  by_cases e : i = h
  · subst h
    exact ⟨rfl, (R.row i).injective he⟩
  rcases R.separate i h e with hlt | hgt
  · exact False.elim ((hlt a b).ne he)
  · exact False.elim ((hgt b a).ne he.symm)

theorem det {x y z} (e : R.Arc x y) (f : R.Arc x z) : y = z := by
  cases e with
  | step x _ h =>
    cases f with
    | step => rfl
    | jump i a => exact False.elim (h i a rfl)
  | jump i a =>
    generalize he : R.pos i a = w at f
    cases f with
    | step x _ h => exact False.elim (h i a he)
    | jump j b =>
      obtain ⟨rfl, rfl⟩ := R.inj he
      rfl

theorem bound_tail {x y} (e : R.Arc x y) : x + 1 < n := by
  cases e with
  | step _ h _ => exact h
  | jump i a => exact R.bound i a

theorem begin_outer (i : Fin (k+1)) : R.outer (R.pos i 0) := by
  intro j
  by_cases h : i = j
  · exact .inl (by rw [h])
  rcases R.separate i j h with hlt | hgt
  · exact .inl (hlt _ _).le
  · exact .inr (hgt _ _)

theorem row_walk {C : ℕ → Prop}
    (walk : ∀ ⦃x y⦄, R.Arc x y → C x → C y)
    (i a b : Fin (k+1)) (hab : a.val+1 = b.val) (hz : C (R.pos i a+1)) :
    C (R.pos i b) := by
  have move (t : ℕ) (lo : R.pos i a+1 ≤ t) (hi : t ≤ R.pos i b) : C t := by
    induction lo with
    | refl => exact hz
    | @step t h ih =>
      have hlow : R.pos i a + 1 ≤ t := h
      apply walk (.step t (by have := R.bound i b; omega) ?_) (ih (by omega))
      intro j c he
      by_cases e : i = j
      · subst j
        have h₁ : a < c := (R.row i).lt_iff_lt.mp (by omega)
        have h₂ : c < b := (R.row i).lt_iff_lt.mp (by omega)
        omega
      rcases R.separate i j e with hl | hr
      · have := hl b c
        omega
      · have := hr c a
        omega
  exact move _ (R.row i (show a < b by omega)) le_rfl

theorem traverse {C : ℕ → Prop} (walk : ∀ ⦃x y⦄, R.Arc x y → C x → C y)
    (i : Fin (k+1)) (h : C (R.pos i 0)) : C (R.pos i (last k) + 1) := by
  have visit (j : ℕ) (hj : j ≤ k) : C (R.pos (next^[j] i) ⟨j, by omega⟩) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact R.row_walk walk _ ⟨j, by omega⟩ _ rfl (walk (.jump _ _) (ih (by omega)))
  have ht := walk (.jump (next^[k] i) (last k)) (visit k le_rfl)
  rwa [← Function.iterate_succ_apply' next k i, next_cycle] at ht

theorem reaches {C : ℕ → Prop} (start : C 0)
    (walk : ∀ ⦃x y⦄, R.Arc x y → C x → C y) : ∀ t < n, C t := by
  have outside (t : ℕ) (ht : t < n) (ho : R.outer t) : C t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => exact start
      | succ t =>
        by_cases hit : ∃ i, R.pos i (last k) = t
        · obtain ⟨i, he⟩ := hit
          have hle : R.pos i 0 ≤ t :=
            he ▸ (R.row i).monotone (show (0 : Fin (k+1)) ≤ last k from Fin.zero_le _)
          have := R.traverse walk i (ih _ (by omega) (by omega) (R.begin_outer i))
          rwa [he] at this
        have outer' : R.outer t := by
          intro i
          have := ho i
          have hne : R.pos i (last k) ≠ t := fun e => hit ⟨i, e⟩
          omega
        apply walk (.step t ht ?_) (ih t (by omega) (by omega) outer')
        intro i a he
        have := ho i
        have hne : R.pos i (last k) ≠ t := fun e => hit ⟨i, e⟩
        have hle : a ≤ last k := show a.val ≤ k by omega
        have hhigh : R.pos i a ≤ R.pos i (last k) := (R.row i).monotone hle
        have hlow : R.pos i 0 ≤ R.pos i a := (R.row i).monotone (Fin.zero_le _)
        omega
  have allRows (a : ℕ) (ha : a ≤ k) : ∀ i, C (R.pos i ⟨a, by omega⟩) := by
    induction a with
    | zero =>
      intro i
      exact outside _ (by have := R.bound i 0; exact Nat.lt_of_succ_lt this) (R.begin_outer i)
    | succ a ih =>
      intro i
      obtain ⟨j, rfl⟩ := next_surj i
      exact R.row_walk walk _ ⟨a, by omega⟩ _ rfl (walk (.jump _ _) (ih (by omega) j))
  intro t ht
  induction t with
  | zero => exact start
  | succ t ih =>
    by_cases h : R.blank t
    · exact walk (.step t ht h) (ih (by omega))
    · unfold blank at h
      push Not at h
      obtain ⟨i, a, rfl⟩ := h
      obtain ⟨j, rfl⟩ := next_surj i
      exact walk (.jump j a) (allRows a.val (by omega) j)

end Array
namespace Array

variable (R : Array n k)

theorem bound_head {x y} (e : R.Arc x y) : y < n := by
  cases e with
  | step _ h _ => exact h
  | jump i a => exact R.bound _ _

/-- A longest path starting at zero is closed under all new steps,
by determinism and maximality. It must visit every index exactly once. -/
theorem route : ∃ p, Path R.Arc (range n) 0 (n-1) p ∧ ∀ t < n, t ∈ p := by
  have hn := R.bound 0 0
  have h0 : 0 ∈ range n := mem_range.mpr (by omega)
  obtain ⟨p, ⟨z, hp⟩, hmax⟩ := Circle.longest_of_bounded
    (fun p => ∃ z, Path R.Arc (range n) 0 z p) List.length (range n).card
    ⟨[0], _, Path.singleton h0⟩ (by rintro _ ⟨_, h⟩; exact h.card_bound)
  have hall : ∀ t < n, t ∈ p := by
    apply R.reaches hp.start_mem
    intro x y e hx
    by_cases h : x = z
    · subst x
      by_contra hy
      have := hmax _ ⟨_, hp.snoc (mem_range.mpr (R.bound_head e)) e hy⟩
      simp only [List.length_append, List.length_singleton] at this
      omega
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i+1 < p.length := by
      by_contra hi'
      have he := hp.last
      rw [List.getLast?_eq_getElem?, show p.length - 1 = i by omega,
        List.getElem?_eq_getElem hi] at he
      exact h (Option.some.inj he)
    rw [R.det e (hp.chain.getElem i hi')]
    exact List.getElem_mem hi'
  have hend := hall (n-1) (by omega)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hend
  have hlast : i = p.length - 1 := by
    by_contra h
    have := R.bound_tail (hp.chain.getElem i (by omega))
    omega
  have he' := hp.last
  rw [List.getLast?_eq_getElem?, ← hlast, List.getElem?_eq_getElem hi, he] at he'
  exact ⟨p, Option.some.inj he' ▸ hp, hall⟩

end Array

end Jackson.Substitution
