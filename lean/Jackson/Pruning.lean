import Jackson.Profile
import Jackson.Density

/-!
# Discarding exceptional groups (§4.4)

First count missing arcs by their tails, then charge the deficit to
their heads. Discarding the bad heads means deleting whole groups.
The parameter t controls both the number discarded and the remaining loss.
-/
namespace Jackson.Pruning
open Finset
open Joining
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {B H K W : Finset V}
    {s : V → V} {k e t : ℕ}

omit [DecidableEq V] in
theorem trim (B : Finset V) (f : V → ℕ) (ht : 0 < t)
    (bound : ∑ b ∈ B, f b ≤ t*t) :
    ∃ R ⊆ B, R.card ≤ t ∧ ∀ b ∈ B, b ∉ R → f b ≤ t := by
  let R := B.filter (fun b => t < f b)
  have sub : R ⊆ B := filter_subset _ _
  refine ⟨R,sub,?_,fun b hb hn => le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hb,h⟩))⟩
  apply Nat.le_of_mul_le_mul_right _ ht
  calc
    _ = ∑ _b ∈ R, t := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ b ∈ R, f b := sum_le_sum (fun _ hb => (mem_filter.mp hb).2.le)
    _ ≤ ∑ b ∈ B, f b := sum_le_sum_of_subset sub
    _ ≤ _ := bound

omit [DecidableEq V] in
theorem count_heads (G : V → V → Prop) (A B : Finset V) :
    ∑ a ∈ A, (outNeighbors G B a).card = ∑ b ∈ B, (inNeighbors G A b).card := by
  classical
  simp only [inNeighbors, outNeighbors, flip, card_eq_sum_ones, sum_filter]
  exact sum_comm

omit [DecidableEq V] in
theorem missing_heads (A B : Finset V)
    (ht : 0 < t) (small : A.card*e ≤ t*t)
    (rows : A.card*B.card ≤ links G A B + A.card*e) :
    ∃ R ⊆ B, R.card ≤ t ∧ ∀ b ∈ B, b ∉ R → A.card ≤ (inNeighbors G A b).card + t := by
  let f := fun b => A.card - (inNeighbors G A b).card
  have count : (∑ b ∈ B, f b) + links G A B = B.card*A.card := by
    rw [links_sum, count_heads, ← sum_add_distrib]
    apply sum_const_nat
    intro b _
    exact Nat.sub_add_cancel (card_le_card fun _ h => (mem_inNeighbors.mp h).1)
  have total : ∑ b ∈ B, f b ≤ t*t := by rw [Nat.mul_comm B.card] at count; omega
  obtain ⟨R,sub,sz,good⟩ := trim B f ht total
  refine ⟨R,sub,sz,fun b hb hn => ?_⟩
  have := good b hb hn
  unfold f at this
  omega

omit [DecidableEq V] in
theorem internal_heads (ho : Oriented G) (ht : 0 < t) (small : W.card*(4*e) ≤ t*t)
    (out : ∀ w ∈ W, W.card ≤ 2*(outNeighbors G W w).card + 2*e) :
    ∃ R ⊆ W, R.card ≤ t ∧ ∀ w ∈ W, w ∉ R → W.card ≤ 2*(inNeighbors G W w).card + t := by
  let f := fun w => W.card + 2*e - 2*(inNeighbors G W w).card
  have deficit : (∑ w ∈ W, f w) + 2 * links G W W = W.card*(W.card+2*e) := by
    rw [links_sum, count_heads, mul_sum, ← sum_add_distrib]
    apply sum_const_nat
    intro w hw
    have := Circle.degree_bound ho hw
    have := out w hw
    exact Nat.sub_add_cancel (by omega)
  have all := sum_le_sum out
  simp only [sum_add_distrib, ← mul_sum, ← links_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at all
  have bound : ∑ w ∈ W, f w ≤ t*t := by nlinarith only [all,deficit,small]
  obtain ⟨R,sub,sz,good⟩ := trim W f ht bound
  refine ⟨R,sub,sz,fun w hw hn => ?_⟩
  have := good w hw hn
  unfold f at this
  omega

theorem singles (base : Packing.Base G K H B s) (ho : Oriented G)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e)
    (cap : K.card ≤ 2*k) (ht : 0 < t) (small : 8*k*e ≤ t*t) :
    ∃ R ⊆ H, R.card ≤ 2*t ∧
      (∀ b ∈ B, b ∉ R → (H \ B).card ≤ (inNeighbors G (H \ B) b).card + t) ∧
      (∀ w ∈ H \ B, w ∉ R → (H \ B).card ≤ 2*(inNeighbors G (H \ B) w).card + t) := by
  let W := H \ B
  have wh : W ⊆ H := sdiff_subset
  have ws : W.card + B.card = H.card := card_sdiff_add_card_eq_card base.paired
  have size := base.size
  have out : ∀ w ∈ W, k ≤ (outNeighbors G W w).card + (outNeighbors G B w).card + e := by
    intro w hw
    have cover : outNeighbors G H w ⊆ outNeighbors G W w ∪ outNeighbors G B w := by
      intro v hv
      obtain ⟨hv,edge⟩ := mem_outNeighbors.mp hv
      by_cases vb : v ∈ B
      · exact mem_union_right _ (mem_outNeighbors.mpr ⟨vb,edge⟩)
      exact mem_union_left _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨hv,vb⟩,edge⟩)
    exact (floor w (mem_sdiff.mpr ⟨base.starts (wh hw),(mem_sdiff.mp hw).2⟩)).trans
      (Nat.add_le_add_right ((card_le_card cover).trans (card_union_le _ _)) _)
  have outW : ∀ w ∈ W, W.card ≤ 2*(outNeighbors G W w).card + 2*e := by
    intro w hw
    have := out w hw
    have maxB : (outNeighbors G B w).card ≤ B.card :=
      card_le_card fun _ h => (mem_outNeighbors.mp h).1
    omega
  have scale := Nat.mul_le_mul_right e (by omega : W.card ≤ 2*k)
  obtain ⟨P,pw,pc,goodW⟩ := internal_heads ho ht (by nlinarith only [scale,small]) outW
  have inside : 2*links G W W ≤ W.card*W.card := by
    rw [← restricted_sum]
    exact (sum_le_sum (s := W) (g := fun _ => W.card) (fun w hw =>
      Nat.le_of_succ_le (Circle.degree_bound ho hw))).trans_eq (sum_const_nat (fun _ _ => rfl))
  have total := sum_le_sum out
  simp only [sum_add_distrib, ← links_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at total
  have row : W.card*B.card ≤ links G W B + W.card*e := by
    have := Nat.mul_le_mul_left W.card (by omega : W.card + 2*B.card ≤ 2*k)
    nlinarith only [this,total,inside]
  obtain ⟨Q,qb,qc,goodB⟩ := missing_heads W B ht (by nlinarith only [scale,small,Nat.zero_le (k*e)]) row
  exact ⟨P ∪ Q,union_subset (pw.trans wh) (qb.trans base.paired),
    (card_union_le _ _).trans (by omega),
    fun b hb hn => goodB b hb (fun h => hn (mem_union_right _ h)),
    fun w hw hn => goodW w hw (fun h => hn (mem_union_left _ h))⟩

end Jackson.Pruning
