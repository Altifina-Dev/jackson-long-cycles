import Jackson.ExactJoinBound
import Jackson.JoinProfile
import Jackson.DegreeGroups

/-! Lemma 14, the cycle of links. I consists of the starts of the simple
rows, X of those of the additional paths. In the mixed case the number
of pairs retained from B can be anything from zero to the whole set. -/

namespace Jackson

open Finset Joining Packing

variable {V : Type*} [DecidableEq V] {D : V → V → Prop}
    {K H B I X S U : Finset V} {s f : V → V} {d E C : ℕ}

namespace Joining

/-- U indexes the base paths actually present. E in these bounds includes
both the error in Definition 13 and the number of omitted base paths. -/
structure LinkBounds (G : V → V → Prop) (U X : Finset V) (E C : ℕ) : Prop where
  pos : 0 < C
  large : 8*(1000000*C)*(1000000*C) ≤ U.card
  small : (2*E + X.card + 1)*(1000000*C) ≤ U.card
  links : ∀ x ∈ X, U.card ≤ C * (inNeighbors G U x).card ∧
    U.card ≤ C * (outNeighbors G U x).card

theorem LinkBounds.span (h : LinkBounds D U X E C) (dense : Dense D U E)
    (dis : Disjoint U X) : Span D (U ∪ X) :=
  dense.span_fraction dis h.pos h.large h.small h.links

/-- In the all-pairs case the base paths are the selected arcs. Otherwise
only the singletons are base paths. -/
def baseStarts (H B I : Finset V) := if H = B then I else I \ B

/-- The extra paths are tested only by their links. In particular neither
endpoint has to lie in the original groups. -/
def AdmissibleLinks (D : V → V → Prop) (H B I X : Finset V) (f : V → V)
    (E C : ℕ) : Prop :=
  LinkBounds (Steps D f) (baseStarts H B I) X
    (E + (targets H B \ baseStarts H B I).card) C

/-- For each fixed reciprocal C of the lower fractions in Lemma 14,
this threshold is affine in the sum of the sublinear error terms. -/
def joinThreshold (C error : ℕ) :=
  let m := 1000000*(3*C)
  C * (8*m*m + 3*m*(error+1))

/-- In a sequence with d tending to infinity the finite threshold holds
eventually whenever all three error terms are little-o of d. -/
theorem joinThreshold_eventually (C : ℕ) (d err missed extra : ℕ → ℕ)
    (large : ∀ c, ∃ N, ∀ n ≥ N, c ≤ d n)
    (small : ∀ c, ∃ N, ∀ n ≥ N, c * err n ≤ d n)
    (loss : ∀ c, ∃ N, ∀ n ≥ N, c * missed n ≤ d n)
    (few : ∀ c, ∃ N, ∀ n ≥ N, c * extra n ≤ d n) :
    ∃ N, ∀ n ≥ N, joinThreshold C (err n + missed n + extra n) ≤ d n := by
  let m := 1000000*(3*C)
  let a := C*(8*m*m+3*m)
  let b := C*(3*m)
  obtain ⟨i, hi⟩ := large (4*a)
  obtain ⟨j, hj⟩ := small (4*b)
  obtain ⟨k, hk⟩ := loss (4*b)
  obtain ⟨l, hl⟩ := few (4*b)
  refine ⟨i+j+k+l, fun n hn => ?_⟩
  have f := hi n (by omega)
  have g := hj n (by omega)
  have h := hk n (by omega)
  have t := hl n (by omega)
  rw [mul_assoc] at g h t
  have eq : joinThreshold C (err n + missed n + extra n) =
      a + b*err n + b*missed n + b*extra n := by
    change C*(8*m*m + 3*m*(err n + missed n + extra n + 1)) = _
    unfold a b
    ring
  rw [eq]
  omega

/-- f is the matching chosen for this collection. It need not agree
with the matching that witnesses the degree conditions. -/
structure SimpleMatching (D : V → V → Prop) (K H B I : Finset V) (f : V → V) : Prop where
  starts : I ⊆ H
  singles : ∀ x ∈ I, x ∉ B → f x = x
  pairs : ∀ x ∈ I, x ∈ B → f x ∈ K \ H ∧ D x (f x)
  inj : Set.InjOn f ↑I

private theorem SimpleMatching.loopless (h : SimpleMatching D K H B I f) (ho : Oriented D) :
    ∀ x ∈ I, ¬ Steps D f x x := by
  intro x hx edge
  change D (f x) x at edge
  by_cases xb : x ∈ B
  · exact ho (h.pairs x hx xb).2 edge
  rw [h.singles x hx xb] at edge
  exact ho edge edge

end Joining

namespace DegreeGroups

/-- Translate the hypotheses at scale d into bounds for the auxiliary
graph. Take a single C for the number of potential bases and both link
supplies. The threshold uses only the degree error, missing base count
and number of extra paths, with no charge for omitted nonbase pairs. -/
theorem admissible_of_linear {L : V → List V} (h : DegreeGroups D K H B s d E)
    (simple : ∀ x ∈ I, Simple K H B x (f x) (L x))
    (pos : 0 < C) (many : d ≤ C * (targets H B).card)
    (small : joinThreshold C
      (E + (targets H B \ baseStarts H B I).card + X.card) ≤ d)
    (extra : ∀ x ∈ X, d ≤ C * (inNeighbors (Steps D f) (baseStarts H B I) x).card ∧
      d ≤ C * (outNeighbors (Steps D f) (baseStarts H B I) x).card) :
    AdmissibleLinks D H B I X f E (3*C) := by
  let U := baseStarts H B I
  let T := targets H B
  let e := E + (T \ U).card
  let m := 1000000*(3*C)
  have starts : I ⊆ H := by
    intro x hx
    rcases simple _ hx with ⟨w, _⟩ | ⟨b, _⟩
    · exact (mem_sdiff.mp w).1
    exact h.base.paired b
  have ut : U ⊆ T := by
    unfold U T baseStarts targets
    split
    · next eq => rwa [← eq]
    exact sdiff_subset_sdiff_left _ starts
  have tk : T ⊆ K := by
    unfold T targets
    split
    · exact h.base.paired.trans h.base.starts
    exact sdiff_subset.trans h.base.starts
  have mp : 0 < m := by unfold m; omega
  change C * (8*m*m + 3*m*(e + X.card + 1)) ≤ d at small
  have fit : 8*m*m + 3*m*(e + X.card + 1) ≤ T.card :=
    Nat.le_of_mul_le_mul_left (small.trans many) pos
  have le : 8*m*m + 3*m*(e + X.card + 1) ≤ d :=
    (Nat.le_mul_of_pos_left _ pos).trans small
  have part := card_sdiff_add_card_eq_card ut
  have pay : (2*e + X.card + 1)*m + e ≤ 3*m*(e + X.card + 1) := by
    have a := Nat.le_mul_of_pos_right e mp
    nlinarith only [a, Nat.zero_le (m*X.card)]
  have low : E + (T \ U).card = e := rfl
  have upper : U.card ≤ 3*d := by
    have cap := (card_le_card (ut.trans tk)).trans h.cap
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · change 8*m*m ≤ U.card
    omega
  · change (2*e + X.card + 1)*m ≤ U.card
    omega
  intro x hx
  obtain ⟨inc, out⟩ := extra x hx
  rw [mul_assoc, mul_assoc]
  exact ⟨upper.trans (Nat.mul_le_mul_left 3 inc), upper.trans (Nat.mul_le_mul_left 3 out)⟩

private theorem paired_links (h : DegreeGroups D K H B s d E) (ho : Oriented D)
    (rows : SimpleMatching D K H B I f) (dis : Disjoint I X)
    (bounds : AdmissibleLinks D H B I X f E C) (eq : H = B)
    (out : ∀ a ∈ K \ H, B.card ≤ (outNeighbors D B a).card + E)
    (inc : ∀ b ∈ B, B.card ≤ (inNeighbors D (K \ H) b).card + E) :
    Span (Steps D f) (I ∪ X) := by
  subst B
  simp only [AdmissibleLinks, baseStarts, targets, ↓reduceIte] at bounds
  have size := h.base.size
  have hi := card_sdiff_add_card_eq_card rows.starts
  have ka := card_sdiff_add_card_eq_card h.base.starts
  have sub : I.image f ⊆ K \ H := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (rows.pairs x hx (rows.starts hx)).1
  have img := card_sdiff_add_card_eq_card sub
  rw [card_image_iff.mpr rows.inj] at img
  have send : ∀ x ∈ I, I.card ≤ (outNeighbors (Steps D f) I x).card + E := by
    intro x hx
    have low := out _ (rows.pairs x hx (rows.starts hx)).1
    have loss := outgoing D f x H I
    omega
  apply bounds.span _ dis
  refine ⟨rows.loopless ho, ?_, ?_, .inr ?_⟩
  · intro x hx
    have := send x hx
    omega
  · intro x hx
    have low := inc x (rows.starts hx)
    have loss := incoming D f (K \ H) I x
    omega
  intro x hx
  have := send x hx
  omega

private theorem mixed_links (h : DegreeGroups D K H B s d E) (ho : Oriented D)
    (rows : SimpleMatching D K H B I f) (dis : Disjoint I X)
    (bounds : AdmissibleLinks D H B I X f E C) (ne : H ≠ B)
    (outW : ∀ w ∈ H \ B, (H \ B).card ≤ 2*(outNeighbors D (H \ B) w).card + E)
    (incW : ∀ w ∈ H \ B, (H \ B).card ≤ 2*(inNeighbors D (H \ B) w).card + E)
    (incB : ∀ b ∈ B, (H \ B).card ≤ (inNeighbors D (H \ B) b).card + E)
    (outA : ∀ a ∈ K \ H, d ≤ (outNeighbors D H a).card + E) :
    Span (Steps D f) (I ∪ X) := by
  let W := H \ B
  let U := I \ B
  let P := I ∩ B
  let T := U ∪ X
  simp only [AdmissibleLinks, baseStarts, targets, ite_eq_right ne] at bounds
  change LinkBounds (Steps D f) U X (E + (W \ U).card) C at bounds
  have uw : U ⊆ W := sdiff_subset_sdiff_left _ rows.starts
  have ui : U ⊆ I := sdiff_subset
  have pb : P ⊆ B := inter_subset_right
  have pi : P ⊆ I := inter_subset_left
  have fixed : ∀ x ∈ U, f x = x := fun x hx => rows.singles x (ui hx) (mem_sdiff.mp hx).2
  have img : U.image f = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      rwa [fixed _ hx]
    intro hz
    exact mem_image.mpr ⟨z, hz, fixed z hz⟩
  have count := card_sdiff_add_card_eq_card uw
  have dense : Dense (Steps D f) U (E + (W \ U).card) := by
    refine ⟨fun x hx => rows.loopless ho x (ui hx), ?_, ?_, .inl ?_⟩
    · intro x hx
      have low : W.card ≤ 2*(outNeighbors D W x).card + E := outW _ (uw hx)
      have loss := outgoing D f x W U
      rw [fixed x hx] at loss
      omega
    · intro x hx
      have low : W.card ≤ 2*(inNeighbors D W x).card + E := incW _ (uw hx)
      have loss := incoming D f W U x
      rw [img] at loss
      omega
    intro x hx y hy e e'
    simp only [Steps, fixed x hx, fixed y hy] at e e'
    exact ho e e'
  have cyc : Span (Steps D f) T := bounds.span dense (Disjoint.mono_left ui dis)
  have sep : Disjoint P T := disjoint_union_right.mpr
    ⟨disjoint_left.mpr fun _ hp hu => (mem_sdiff.mp hu).2 (pb hp), Disjoint.mono_left pi dis⟩
  have parts : P ∪ T = I ∪ X := by
    dsimp [T, U, P]
    rw [← union_assoc, union_comm (I ∩ B), sdiff_union_inter]
  rw [← parts]
  apply cyc.insert_pairs sep
  intro a ha b hb
  have a₁ := incoming D f W U a
  rw [img] at a₁
  have a₂ : W.card ≤ (inNeighbors D W a).card + E := incB _ (pb ha)
  have a₃ : (inNeighbors (Steps D f) U a).card ≤ (inNeighbors (Steps D f) T a).card := by
    apply card_le_card
    intro z hz
    exact mem_inNeighbors.mpr ⟨mem_union_left _ (mem_inNeighbors.mp hz).1, (mem_inNeighbors.mp hz).2⟩
  have b₁ := outA _ (rows.pairs b (pi hb) (pb hb)).1
  have b₂ := outgoing D f b H I
  have sub : outNeighbors (Steps D f) I b ⊆
      outNeighbors (Steps D f) T b ∪ outNeighbors (Steps D f) P b := by
    intro z hz
    obtain ⟨zi, edge⟩ := mem_outNeighbors.mp hz
    by_cases zb : z ∈ B
    · exact mem_union_right _ (mem_outNeighbors.mpr ⟨mem_inter.mpr ⟨zi, zb⟩, edge⟩)
    exact mem_union_left _ (mem_outNeighbors.mpr
      ⟨mem_union_left _ (mem_sdiff.mpr ⟨zi, zb⟩), edge⟩)
  have b₃ := (card_le_card sub).trans (card_union_le _ _)
  have tc : T.card ≤ U.card + X.card := card_union_le _ _
  have splitI : U.card + P.card = I.card := card_sdiff_add_card_inter I B
  have splitH : W.card + B.card = H.card := card_sdiff_add_card_eq_card h.base.paired
  have loss := card_sdiff_add_card_eq_card rows.starts
  have cap := h.cap
  have size := h.base.size
  have pos := bounds.pos
  have room := (Nat.mul_le_mul_left _ (show 100 ≤ 1000000*C by omega)).trans bounds.small
  omega

/-- A spanning cycle in the link graph, including every selected pair. -/
theorem link_cycle (h : DegreeGroups D K H B s d E) (ho : Oriented D)
    (rows : SimpleMatching D K H B I f) (dis : Disjoint I X)
    (bounds : AdmissibleLinks D H B I X f E C) :
    Span (Steps D f) (I ∪ X) := by
  rcases h.kind with ⟨eq, outA, incB⟩ | ⟨ne, outW, incW, incB, outA⟩
  · exact h.paired_links ho rows dis bounds eq outA incB
  exact h.mixed_links ho rows dis bounds ne outW incW incB outA

end DegreeGroups
end Jackson
