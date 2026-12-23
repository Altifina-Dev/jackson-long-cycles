import Jackson.Reservations
import Jackson.Successors

/-! The two density counts for joining (§4.3). The base graph may be
nearly regular and oriented or almost complete in both directions. -/
namespace Jackson.Joining
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B L R X T : Finset V} {e t : ℕ}

structure Dense (G : V → V → Prop) (B : Finset V) (e : ℕ) : Prop where
  loopless : ∀ a ∈ B, ¬ G a a
  out : ∀ a ∈ B, B.card ≤ 2*(outNeighbors G B a).card + 2*e
  inc : ∀ a ∈ B, B.card ≤ 2*(inNeighbors G B a).card + 2*e
  cases : (∀ a ∈ B, ∀ b ∈ B, G a b → ¬ G b a) ∨
    (∀ a ∈ B, B.card ≤ (outNeighbors G B a).card + e)

omit [DecidableEq V] in
theorem Dense.few_missing (h : Dense G B e) (u) (hu : u ∈ B) :
    (B.filter (fun v => ¬ G u v ∧ ¬ G v u)).card ≤ 2*e := by
  classical
  have he : B.filter (fun v => ¬ G u v ∧ ¬ G v u) =
      B \ (outNeighbors G B u ∪ inNeighbors G B u) := by
    ext z
    simp
    tauto
  rw [he]
  have sub : outNeighbors G B u ∪ inNeighbors G B u ⊆ B :=
    union_subset (fun _ hm => (mem_outNeighbors.mp hm).1)
      (fun _ hm => (mem_inNeighbors.mp hm).1)
  have := card_sdiff_add_card_eq_card sub
  rcases h.cases with hor | complete
  · have hd : Disjoint (outNeighbors G B u) (inNeighbors G B u) := by
      exact disjoint_left.mpr fun v hv h' =>
        hor u hu v (mem_outNeighbors.mp hv).1 (mem_outNeighbors.mp hv).2 (mem_inNeighbors.mp h').2
    rw [card_union_of_disjoint hd] at this
    have := h.out u hu
    have := h.inc u hu
    omega
  · have := complete u hu
    have := card_le_card (show outNeighbors G B u ⊆ outNeighbors G B u ∪ inNeighbors G B u
      from subset_union_left)
    omega

noncomputable def links (G : V → V → Prop) (L R : Finset V) :=
  ((L ×ˢ R).filter fun p => G p.1 p.2).card

omit [DecidableEq V] in
theorem links_sum (G : V → V → Prop) (L R : Finset V) :
    links G L R = ∑ a ∈ L, (outNeighbors G R a).card := by
  simp only [links, outNeighbors, card_eq_sum_ones, sum_filter, sum_product]

omit [DecidableEq V] in
theorem links_mono (G : V → V → Prop) {A C : Finset V} (ha : A ⊆ L) (hc : C ⊆ R) :
    links G A C ≤ links G L R :=
  card_le_card (filter_subset_filter _ (product_subset_product ha hc))

omit [DecidableEq V] in
theorem restricted_sum (G : V → V → Prop) (A : Finset V) :
    ∑ a ∈ A, ((inNeighbors G A a).card + (outNeighbors G A a).card) = 2*links G A A := by
  rw [sum_add_distrib, Successors.degree_sum, links_sum]
  omega

theorem Dense.internal (h : Dense G B e) (sub : L ⊆ B) :
    L.card * L.card ≤ 2*links G L L + L.card * (2*e) := by
  have one : ∀ a ∈ L, L.card ≤ (inNeighbors G L a).card + (outNeighbors G L a).card + 2*e := by
    intro a ha
    let missed := B.filter (fun v => ¬ G a v ∧ ¬ G v a)
    have cover : L ⊆ inNeighbors G L a ∪ outNeighbors G L a ∪ missed := by
      intro v hv
      by_cases e₁ : G a v
      · exact mem_union_left _ (mem_union_right _ (mem_outNeighbors.mpr ⟨hv,e₁⟩))
      by_cases e₂ : G v a
      · exact mem_union_left _ (mem_union_left _ (mem_inNeighbors.mpr ⟨hv,e₂⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨sub hv,e₁,e₂⟩)
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (h.few_missing a (sub ha))))
  have := sum_le_sum one
  rw [sum_add_distrib, restricted_sum] at this
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using this

theorem Dense.across (h : Dense G B e) (ls : L ⊆ B) (rs : R ⊆ B)
    (small : 100*e ≤ B.card) (bigL : 49*B.card ≤ 100*L.card)
    (bigR : 49*B.card ≤ 100*R.card) :
    B.card*B.card ≤ 256 * links G L R := by
  let I := L ∩ R
  by_cases large : B.card ≤ 8*I.card
  · have lower := h.internal (show I ⊆ B from inter_subset_left.trans ls)
    have upper : links G I I ≤ links G L R := links_mono G inter_subset_left inter_subset_right
    have := Nat.mul_le_mul large large
    have := Nat.mul_le_mul_left I.card (show 12*e ≤ I.card by omega)
    nlinarith
  have minL : B.card ≤ 3 * L.card := by omega
  have goal : B.card * L.card ≤ 10 * links G L R := by
    rcases h.cases with hor | complete
    · have inner : 2*links G L L ≤ L.card*L.card := by
        rw [← restricted_sum]
        rw [← sum_const_nat (s := L) (m := L.card) (f := fun _ => L.card) (fun _ _ => rfl)]
        apply sum_le_sum
        intro a ha
        have hd : Disjoint (inNeighbors G L a) (outNeighbors G L a) :=
          disjoint_left.mpr fun b hb hb' => hor b (ls (mem_inNeighbors.mp hb).1)
            a (ls ha) (mem_inNeighbors.mp hb).2 (mem_outNeighbors.mp hb').2
        rw [← card_union_of_disjoint hd]
        exact card_le_card (union_subset (fun _ hm => (mem_inNeighbors.mp hm).1)
          (fun _ hm => (mem_outNeighbors.mp hm).1))
      let F := B \ (L ∪ R)
      have bound : ∀ a ∈ L, B.card ≤
          2*((outNeighbors G L a).card + (outNeighbors G R a).card + F.card) + 2*e := by
        intro a ha
        have cover : outNeighbors G (L ∪ R) a ⊆ outNeighbors G L a ∪ outNeighbors G R a := by
          intro v hv
          obtain ⟨hm,edge⟩ := mem_outNeighbors.mp hv
          exact mem_union.mpr ((mem_union.mp hm).imp
            (fun h => mem_outNeighbors.mpr ⟨h,edge⟩) (fun h => mem_outNeighbors.mpr ⟨h,edge⟩))
        have := (card_le_card cover).trans (card_union_le _ _)
        have := Successors.restrict_degree G a B (L ∪ R)
        have := h.out a (ls ha)
        unfold F
        omega
      have count := sum_le_sum bound
      simp only [sum_add_distrib, ← mul_sum, ← links_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at count
      have sizes : F.card + (L ∪ R).card = B.card :=
        card_sdiff_add_card_eq_card (union_subset ls rs)
      have sizes' : (L ∪ R).card + I.card = L.card + R.card := card_union_add_card_inter _ _
      have hm : 5*(L.card + 2*F.card + 2*e) ≤ 4*B.card := by omega
      nlinarith only [inner, count, Nat.mul_le_mul_left L.card hm]
    · have col : ∀ a ∈ L, B.card ≤ 3 * (outNeighbors G R a).card := by
        intro a ha
        have := complete a (ls ha)
        have := Successors.restrict_degree G a B R
        have := card_sdiff_add_card_eq_card rs
        omega
      have count := sum_le_sum col
      simp only [← mul_sum, ← links_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at count
      nlinarith
  nlinarith only [goal,Nat.mul_le_mul_left B.card minL,Nat.zero_le (links G L R)]

end Jackson.Joining
