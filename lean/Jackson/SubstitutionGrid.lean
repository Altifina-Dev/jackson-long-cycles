import Jackson.Substitution
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

/-! Common cycles in many columns of the translated sample. -/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {V : Type*} {m n k L d b : ℕ}

def next (i : Fin (k+1)) : Fin (k+1) :=
  if h : i.val < k then ⟨i.val + 1, by omega⟩ else 0

/-- Orbit extraction for a finite nonempty function. -/
theorem orbit (φ : Fin (n+1) → Fin (n+1)) :
    ∃ k ≤ n, ∃ ρ : Fin (k+1) → Fin (n+1), Function.Injective ρ ∧
      ∀ i, φ (ρ i) = ρ (next i) := by
  let P (j : ℕ) := 0 < j ∧ ∃ x, φ^[j] x = x
  have diff {a b : ℕ} {x} (hlt : a < b) (he : φ^[a] x = φ^[b] x) : P (b-a) := by
    refine ⟨by omega, φ^[a] x, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, he]
  have hex : ∃ j, P j := by
    obtain ⟨a, c, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n+2) => φ^[i.val] 0) (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, diff (show a.val < c.val from h) he⟩
    · exact ⟨_, diff (show c.val < a.val from h) he.symm⟩
  let j := Nat.find hex
  obtain ⟨hj, x, hx⟩ := (show P j from Nat.find_spec hex)
  let ρ (i : Fin (j-1+1)) := φ^[i.val] x
  have hinj : Function.Injective ρ := by
    intro a c he
    change φ^[a.val] x = φ^[c.val] x at he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hmin : j ≤ c.val - a.val := Nat.find_min' hex (diff h he)
      omega
    · have hmin : j ≤ a.val - c.val := Nat.find_min' hex (diff h he.symm)
      omega
  have := Fintype.card_le_of_injective ρ hinj
  simp only [Fintype.card_fin] at this
  refine ⟨j-1, by omega, ρ, hinj, ?_⟩
  intro i
  simp only [ρ, next, ← Function.iterate_succ_apply']
  split
  · rfl
  · rw [show i.val.succ = j by omega]
    exact hx

/-- The order on the rows may differ from their order around the
auxiliary cycle. Each row is itself increasing along the old path. -/
structure Grid (G : Fin m → Fin m → Prop) (k : ℕ) where
  pos : Fin (k+1) → Fin (k+1) → Fin m
  row : ∀ i, StrictMono (pos i)
  separate : ∀ i j, i ≠ j →
    (∀ a b, pos i a < pos j b) ∨ (∀ a b, pos j a < pos i b)
  edge : ∀ i a, G (pos i a) (pos (next i) a)

theorem grid_of_shifts [NeZero m] {G : Fin m → Fin m → Prop}
    (f : Sample n m) (φ : Fin (n+1) → Fin (n+1)) (W : Finset (Fin L))
    (hw : n < W.card) (safe : ∀ i, ¬ cramped L f i)
    (arrows : ∀ t ∈ W, ∀ i, G (move t (f i)) (move t (f (φ i)))) :
    ∃ k ≤ n, Nonempty (Grid G k) := by
  obtain ⟨k, hk, ρ, inj, follow⟩ := orbit φ
  let col (a : Fin (k+1)) := W.orderEmbOfFin rfl ⟨a.val, by omega⟩
  have colmem (a) : col a ∈ W := W.orderEmbOfFin_mem rfl _
  have ordered : StrictMono col := by
    intro a b h
    exact (W.orderEmbOfFin rfl).strictMono (show (⟨a.val, by omega⟩ : Fin W.card) <
      ⟨b.val, by omega⟩ from h)
  let v (i a : Fin (k+1)) := move (col a) (f (ρ i))
  have coord (i a) : (v i a).val = (f (ρ i)).val + (col a).val :=
    move_val (by by_contra h; exact safe (ρ i) (.inl (by omega)))
  have rows (i j) (hne : i ≠ j) (h : (f (ρ i)).val ≤ (f (ρ j)).val) :
      ∀ a b, v i a < v j b := by
    have gap : (f (ρ i)).val + L ≤ (f (ρ j)).val := by
      by_contra hn
      exact safe (ρ j) (.inr ⟨ρ i, fun he => hne (inj he.symm), h, by omega⟩)
    intro a b
    change (v i a).val < (v j b).val
    rw [coord, coord]
    have := (col a).isLt
    omega
  refine ⟨k, hk, ⟨v, ?_, ?_, ?_⟩⟩
  · intro i a b h
    change (v i a).val < (v i b).val
    rw [coord, coord]
    exact Nat.add_lt_add_left (ordered h) _
  · intro i j h
    rcases le_total (f (ρ i)).val (f (ρ j)).val with h' | h'
    · exact .inl (rows _ _ h h')
    · exact .inr (rows _ _ h.symm h')
  · intro i a
    have h := arrows (col a) (colmem a) (ρ i)
    rw [follow] at h
    exact h

/-- Uniform ordered-substitution array for any reciprocal density.
The directed graph may have opposite arcs. A loop-free graph gives
at least two rows since every column is an auxiliary cycle. -/
theorem dense_grid (b : ℕ) (hb : 0 < b) :
    ∃ n M : ℕ, ∀ m ≥ M, ∀ G : Fin m → Fin m → Prop,
      (∀ x, m ≤ b * (univ.filter (G x)).card) →
      ∃ k ≤ n, Nonempty (Grid G k) := by
  obtain ⟨n, est⟩ := sample_size b hb
  let L := 2*((n+1)^(n+1)*n)+1
  refine ⟨n, 4*(n+1)*(n+2)*L+1, ?_⟩
  intro m hm G deg
  have : NeZero m := ⟨by omega⟩
  let holes (x) := (univ.filter (fun y => ¬ G x y)).card
  obtain ⟨z, _, hmax⟩ := exists_max_image univ holes univ_nonempty
  have he : (univ.filter (G z)).card + holes z = m := by
    unfold holes
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  have hden := est m (holes z) (by omega) (by
    rw [show m - holes z = (univ.filter (G z)).card by omega]
    exact deg z)
  obtain ⟨f, φ, W, hw, safe, arrows⟩ := shifts_with_pattern G (fun x => hmax x (mem_univ _))
    hden (L := L) (by omega) (by unfold L; omega)
  exact grid_of_shifts f φ W hw safe arrows

end Jackson.Substitution
