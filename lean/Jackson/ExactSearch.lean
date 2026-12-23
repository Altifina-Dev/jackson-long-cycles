import Jackson.ExactSearchCore
import Jackson.ExactSearchWeights

/-!
# Successors on a path, Lemmas 11 and 12 of the 17 December manuscript

Orders count vertices. The same map s gives the immediate successor at
every nonfinal position on Z. In particular U.image s is the actual U⁺.
All thresholds precede the choice of graph, path, ends and eligible set.
-/

namespace Jackson

open Finset
universe u

namespace Search

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {D U T : Finset V} {x a : V} {z : List V} {s : V → V}
    {k n d : ℕ} {δ : ℝ}

/-- Passage from reciprocal integral tolerances to an arbitrary real tolerance. -/
theorem real_row (hn : 0 < n) (hδ : 1 ≤ n * δ) (row : n * (k - d) ≤ k) :
    (1 - δ) * k ≤ (d : ℝ) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have lt : n*k ≤ k + n*d := by
    have := Nat.mul_le_mul_left n (show k ≤ k - d + d by omega)
    rw [Nat.mul_add] at this
    omega
  have le : (n : ℝ)*k ≤ k + (n : ℝ)*d := by exact_mod_cast lt
  apply le_of_mul_le_mul_left _ pos
  linarith only [le, mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) k)]

/-- Equation (8), keeping the order of the union and the overlap decomposition. -/
theorem union_bound (ho : Oriented G) (hp : Path G D a x z)
    (succ : Successors G z.toFinset x s U)
    (row : ∀ v ∈ U, (1 - δ) * k ≤ ((outNeighbors G (U.image s) v).card : ℝ)) :
    (U ∪ U.image s).card ≤ z.length ∧
    (U ∪ U.image s).card = (U ∩ U.image s).card + 2 * (U.image s \ U).card ∧
    (2 - 2*δ) * k ≤ ((U ∪ U.image s).card : ℝ) := by
  have total := card_union_add_card_inter U (U.image s)
  have size := succ.image_size
  have split := card_sdiff_add_card_inter (U.image s) U
  rw [inter_comm] at split
  have sub := card_le_card (union_subset (succ.sub.trans (erase_subset _ _)) succ.image_sub)
  rw [List.toFinset_card_of_nodup hp.nodup] at sub
  refine ⟨sub, by omega, ?_⟩
  let d := ⌈(1-δ)*k⌉₊
  have est := succ.overlap (d := d) (e := 0) ho (fun v hv => Nat.ceil_le.mpr (row v hv))
  have realEst : 2 * (d : ℝ) ≤ ((U ∪ U.image s).card : ℝ) := by
    exact_mod_cast (show 2*d ≤ (U ∪ U.image s).card by omega)
  have lower : (1-δ)*k ≤ (d : ℝ) := Nat.le_ceil _
  linarith

/-- Equation (7) with the successor map fixed on the whole path. -/
def Target (G : V → V → Prop) (D : Finset V) (x : V) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ a z s U, Path G D a x z ∧ Substitution.Immediate z s ∧
    Successors G z.toFinset x s U ∧
    ∀ v ∈ U, (1-δ)*k ≤ ((outNeighbors G (U.image s) v).card : ℝ)

/-- The path bound also holds when the cap in the first assertion fails. -/
theorem end_path (ho : Oriented G) (hδ : 0 < δ)
    (search : (∀ a z, Path G D a x z → z.length ≤ 3*k) → Target G D x k δ) :
    ∃ a z, Path G D a x z ∧ (2-2*δ)*k ≤ (z.length : ℝ) := by
  by_cases cap : ∀ a z, Path G D a x z → z.length ≤ 3*k
  · obtain ⟨a,z,s,U,hp,_,succ,row⟩ := search cap
    obtain ⟨sub,_,lower⟩ := union_bound ho hp succ row
    exact ⟨a,z,hp,lower.trans (by exact_mod_cast sub)⟩
  · push Not at cap
    obtain ⟨a,z,hp,gt⟩ := cap
    have lt : 3*(k : ℝ) < z.length := by exact_mod_cast gt
    exact ⟨a,z,hp,by linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) k)]⟩

end Search

/-- Lemma 11. One threshold works simultaneously for the capped successor
assertion, the unrestricted ending path and its reversal for indegrees. -/
theorem lemma11 (δ : ℝ) (hδ : 0 < δ) (_upper : δ ≤ 1/100) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V : Type u} [DecidableEq V] (G : V → V → Prop)
      (D : Finset V) (x : V), Oriented G → Strong G D → x ∈ D →
      ((∀ v ∈ D, k ≤ (outNeighbors G D v).card) →
        ((∀ a z, Path G D a x z → z.length ≤ 3*k) → Search.Target G D x k δ) ∧
        ∃ a z, Path G D a x z ∧ (2-2*δ)*k ≤ (z.length : ℝ)) ∧
      ((∀ v ∈ D, k ≤ (inNeighbors G D v).card) →
        ∃ y z, Path G D x y z ∧ (2-2*δ)*k ≤ (z.length : ℝ)) := by
  let n := 100 + ⌈1/δ⌉₊
  have hn : 100 ≤ n := by unfold n; omega
  have scale : 1 ≤ (n : ℝ) * δ := by
    apply (div_le_iff₀ hδ).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1/δ⌉₊ ≤ n by unfold n; omega))
  obtain ⟨k₀, search⟩ := immediate_search.{u} n hn
  refine ⟨k₀+1, ?_⟩
  intro k hk V inst G D x ho hs hx
  have get (F : V → V → Prop) (ori : Oriented F) (strong : Strong F D)
      (deg : ∀ v ∈ D, k ≤ (outNeighbors F D v).card)
      (cap : ∀ a z, Path F D a x z → z.length ≤ 3*k) : Search.Target F D x k δ := by
    obtain ⟨a,z,s,U,hp,imm,succ,row⟩ := search k (by omega) (by omega) F D x ori strong hx deg cap
    exact ⟨a,z,s,U,hp,imm,succ,fun v hv =>
      Search.real_row (by omega : 0 < n) scale (row v hv)⟩
  constructor
  · intro deg
    exact ⟨get G ho hs deg, Search.end_path ho hδ (get G ho hs deg)⟩
  · intro deg
    have rev : Strong (flip G) D := by
      intro a ha b hb
      obtain ⟨_,hp⟩ := hs b hb a ha
      exact ⟨_,hp.reverse⟩
    have ori : Oriented (flip G) := fun _ _ e => ho e
    obtain ⟨y,z,hp,len⟩ := Search.end_path ori hδ (get _ ori rev deg)
    exact ⟨y,_,hp.reverse,by rwa [List.length_reverse]⟩

namespace Substitution

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B T : Finset V} {s : V → V} {k : ℕ} {η : ℝ}

/-- The two strict bounds in the second alternative are simultaneous.
All vertices after the departure are in B₀ minus the separator. -/
def SmallEscape (G : V → V → Prop) (B T : Finset V) (s : V → V) (k : ℕ) (η : ℝ) : Prop :=
  ∃ w ∈ T, ∃ F ⊆ B, (F.card : ℝ) < η*k ∧
    ∃ K ⊆ B \ F, K.Nonempty ∧ Strong G K ∧ Circle.Closed G (B \ F) K ∧
      (∃ y z p, G w y ∧ Path G (B \ F) y z p ∧ z ∈ K) ∧
      ∀ v ∈ K, ((outNeighbors G (T.image s) v).card : ℝ) < η*k

theorem escape_ceil : Escape G B T s ⌈η*k⌉₊ ↔ SmallEscape G B T s k η := by
  simp only [Escape, SmallEscape, Nat.lt_ceil]

end Substitution

/-- Lemma 12. Both ends are specified. The conclusion works with any
extension of the immediate successor map to the ambient type. -/
theorem lemma12 (δ η : ℝ) (_hδ : 0 < δ) (upper : δ ≤ 1/100)
    (hη : 0 < η) (ratio : η < δ/10) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {V : Type u} [DecidableEq V] (G : V → V → Prop)
      (J : Finset V) (x y : V) (z : List V) (T : Finset V) (s : V → V),
      (∀ v ∈ J, (1-δ/4)*k ≤ ((outNeighbors G J v).card : ℝ)) →
      x ≠ y → Path G J x y z → (∀ p, Path G J x y p → p.length ≤ z.length) →
      z.length ≤ 3*k → T.Nonempty → T ⊆ z.toFinset.erase y →
      ((z.toFinset \ T).card : ℝ) ≤ δ*k/4 → Substitution.Immediate z s →
      (∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ U,
        (1-δ)*k ≤ ((outNeighbors G (U.image s) v).card : ℝ)) ∨
      Substitution.SmallEscape G (J \ z.toFinset) T s k η := by
  let b := ⌈3/η⌉₊
  have bp : 0 < b := Nat.ceil_pos.mpr (by positivity)
  have scale : 3 ≤ (b : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  obtain ⟨r₀, leave⟩ := Substitution.leave.{u} b bp
  refine ⟨⌈((r₀ : ℝ)+1)/η⌉₊, ?_⟩
  intro k hk V inst G J x y z T s deg _ hp best cap ne sub small imm
  have large : (r₀ : ℝ) + 1 ≤ η*k := by
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp (Nat.ceil_le.mp hk)
  let r := ⌈η*k⌉₊
  let d := ⌈(1-δ)*k⌉₊
  have up : η*k ≤ (r : ℝ) := Nat.le_ceil _
  have ge : r₀ ≤ r := by
    exact_mod_cast (show (r₀ : ℝ) ≤ r by linarith)
  have ts := sub.trans (erase_subset _ _)
  have len := List.toFinset_card_of_nodup hp.nodup
  have size : T.card ≤ b*r := by
    have lim := card_le_card ts
    have bound : 3*k ≤ b*r := by
      have H : 3*(k : ℝ) ≤ (b : ℝ)*r := by
        linarith only [mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α := ℝ) k),
          mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) b)]
      exact_mod_cast H
    omega
  have eligible (v) (hv : v ∈ T) : v ∈ z ∧ v ≠ y :=
    ⟨List.mem_toFinset.mp (ts hv), (mem_erase.mp (sub hv)).1⟩
  rw [card_sdiff_of_subset ts, len] at small
  have room : 10*η*k ≤ δ*k :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have dcap : (d : ℝ) < (1-δ)*k + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have rcap : (r : ℝ) < η*k + 1 := Nat.ceil_lt_add_one (by positivity)
  have floor (v) (hv : v ∈ T) :
      d + (z.length - T.card) + 2*r ≤ (outNeighbors G J v).card := by
    have fl := deg v (hp.inside v (eligible v hv).1)
    have estimate : (d : ℝ) + ((z.length - T.card : ℕ) : ℝ) + 2*r ≤
        (outNeighbors G J v).card := by
      linarith only [fl, small, room, dcap, rcap, large, Nat.cast_nonneg (α := ℝ) r₀]
    exact_mod_cast estimate
  rcases leave r ge s d hp best imm eligible ne size floor with ⟨U,us,un,row⟩ | esc
  · exact .inl ⟨U,us,un,fun v hv => Nat.ceil_le.mp (row v hv)⟩
  · exact .inr (Substitution.escape_ceil.mp esc)

end Jackson
