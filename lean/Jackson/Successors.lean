import Jackson.Regular
import Jackson.Moves
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting successors (§4.1 and §4.4)

We encode the successor map on the ambient vertex type and consult it
only at nonfinal positions. The overlap estimate needs injectivity, the
two equal cardinalities and orientation. For the pairs the only additional
fact needed is that the successor of a nonfinal position is a child.
-/
namespace Jackson
open Finset
universe u

variable {V : Type*} [DecidableEq V] {D : V → V → Prop} {J U Y Z : Finset V}
  {x a : V} {s : V → V} {k d e : ℕ}

structure Successors (D : V → V → Prop) (Z : Finset V) (x : V)
    (s : V → V) (U : Finset V) : Prop where
  last : x ∈ Z
  sub : U ⊆ Z.erase x
  nonempty : U.Nonempty
  next : ∀ a ∈ Z.erase x, s a ∈ Z ∧ D a (s a)
  inj : Set.InjOn s ↑(Z.erase x)

/-- Reciprocal integer tolerances suffice for Lemma gr:search. -/
def SuccessorSearch : Prop :=
  ∀ n : ℕ, 100 ≤ n → ∃ d₀ : ℕ, ∀ d ≥ d₀, 0 < d →
    ∀ {V : Type u} [DecidableEq V] (D : V → V → Prop) (J : Finset V) (x : V),
      Oriented D → Strong D J → x ∈ J →
      (∀ a ∈ J, d ≤ (outNeighbors D J a).card) →
      (∀ a p, Path D J a x p → p.length ≤ 3*d) →
      ∃ a p s U, Path D J a x p ∧ Successors D p.toFinset x s U ∧
        ∀ v ∈ U, n * (d - (outNeighbors D (U.image s) v).card) ≤ d

namespace Successors

theorem image_sub (h : Successors D Z x s U) : U.image s ⊆ Z := by
  intro b hb
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  exact (h.next _ (h.sub hv)).1

theorem image_size (h : Successors D Z x s U) : (U.image s).card = U.card :=
  card_image_iff.mpr (h.inj.mono (show (↑U : Set V) ⊆ ↑(Z.erase x) from fun _ hv => h.sub hv))

theorem restrict_degree (D : V → V → Prop) (a : V) (Y W : Finset V) :
    (outNeighbors D Y a).card ≤ (outNeighbors D W a).card + (Y \ W).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  obtain ⟨hy,e⟩ := mem_outNeighbors.mp hv
  by_cases hw : v ∈ W
  · exact mem_union_left _ (mem_outNeighbors.mpr ⟨hw,e⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hw⟩)

omit [DecidableEq V] in
theorem degree_sum (D : V → V → Prop) (Z : Finset V) :
    ∑ a ∈ Z, (inNeighbors D Z a).card = ∑ a ∈ Z, (outNeighbors D Z a).card := by
  classical
  simp only [inNeighbors, outNeighbors, flip, card_eq_sum_ones, sum_filter]
  exact sum_comm

omit [DecidableEq V] in
theorem sparse_vertex (ho : Oriented D) (hne : Z.Nonempty) :
    ∃ a ∈ Z, 2 * (outNeighbors D Z a).card < Z.card := by
  by_contra! h
  have lt : ∀ a ∈ Z, (inNeighbors D Z a).card < (outNeighbors D Z a).card := by
    intro a ha
    have := Circle.degree_bound ho ha
    have := h a ha
    omega
  exact (sum_lt_sum_of_nonempty hne lt).ne (degree_sum D Z)

theorem overlap (h : Successors D Z x s U) (ho : Oriented D)
    (deg : ∀ v ∈ U, d ≤ (outNeighbors D (U.image s) v).card + e) :
    2*d ≤ (U ∪ U.image s).card + 2*e := by
  let W := U ∩ U.image s
  have card : (U ∪ U.image s).card + W.card = 2 * (U.image s).card := by
    rw [show W = U ∩ U.image s from rfl, card_union_add_card_inter, h.image_size]
    omega
  by_cases hne : W.Nonempty
  · obtain ⟨a,ha,hout⟩ := sparse_vertex ho hne
    have hs : W ⊆ U.image s := inter_subset_right
    have := card_sdiff_add_card_eq_card hs
    have := deg a (mem_inter.mp ha).1
    have := restrict_degree D a (U.image s) W
    omega
  · obtain ⟨a,ha⟩ := h.nonempty
    have := deg a ha
    have bound : (outNeighbors D (U.image s) a).card ≤ (U.image s).card :=
      card_le_card fun _ hmem => (mem_outNeighbors.mp hmem).1
    have empty := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
    omega

theorem twice (h : Successors D Z x s U) (ho : Oriented D)
    (deg : ∀ v ∈ U, d ≤ (outNeighbors D (U.image s) v).card + e) :
    2*d ≤ Z.card + 2*e := by
  apply (h.overlap ho deg).trans
  exact Nat.add_le_add_right (card_le_card (union_subset
    (h.sub.trans (erase_subset _ _)) h.image_sub)) _

/-- Drop long runs and the possible last position. Every other omitted
first vertex of a pair has a distinct successor outside both sets. -/
theorem discard (h : Successors D Z x s U) (ho : Oriented D)
    (deg : ∀ v ∈ U, k ≤ (outNeighbors D (U.image s) v).card + e)
    (cap : Z.card ≤ 2*k) :
    ∃ B ⊆ U.image s \ U, (U.image s \ U).card ≤ B.card + (2*e+1) ∧
      B ⊆ Z.erase x ∧ ∀ b ∈ B, s b ∈ U ∧ s b ∉ U.image s := by
  let Y := U.image s
  let L := (Y \ U).erase x
  let B := L.filter fun v => s v ∈ U
  have ls : L ⊆ Z.erase x := by
    intro b hb
    obtain ⟨hne,hm⟩ := mem_erase.mp hb
    exact mem_erase.mpr ⟨hne,h.image_sub (mem_sdiff.mp hm).1⟩
  have bl : B ⊆ L := filter_subset _ _
  have byu : B ⊆ Y \ U := bl.trans (erase_subset _ _)
  have no : ∀ b ∈ L, s b ∉ Y := by
    intro b hb hm
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    have eq := h.inj (h.sub ha) (ls hb) he
    exact (mem_sdiff.mp (mem_erase.mp hb).2).2 (eq ▸ ha)
  refine ⟨B,byu,?_,bl.trans ls, fun b hb => ⟨(mem_filter.mp hb).2,no b (bl hb)⟩⟩
  have missing : (L \ B).image s ⊆ Z \ (U ∪ Y) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hb
    exact mem_sdiff.mpr ⟨(h.next b (ls hl)).1, fun hu =>
      (mem_union.mp hu).elim (fun ha => hn (mem_filter.mpr ⟨hl,ha⟩)) (no b hl)⟩
  have count := card_le_card missing
  rw [card_image_iff.mpr (h.inj.mono (show (↑(L \ B) : Set V) ⊆ ↑(Z.erase x)
    from fun _ hm => ls (mem_sdiff.mp hm).1))] at count
  have total := card_sdiff_add_card_eq_card
    (show U ∪ Y ⊆ Z from union_subset (h.sub.trans (erase_subset _ _)) h.image_sub)
  have union : 2*k ≤ (U ∪ Y).card + 2*e := h.overlap ho deg
  have lose : (Y \ U).card - 1 ≤ L.card := pred_card_le_card_erase
  have := card_sdiff_add_card_eq_card bl
  change (Y \ U).card ≤ _
  omega

/-- The untrimmed degree profile after the long runs are removed.
W consists of the singleton starts, and the other starts have a mate. -/
theorem pairs (h : Successors D Z x s U) (ho : Oriented D)
    (deg : ∀ v ∈ U, k ≤ (outNeighbors D (U.image s) v).card + e)
    (cap : Z.card ≤ 2*k) :
    ∃ K ⊆ Z, ∃ H B, Packing.Base D K H B s ∧ 2*k ≤ K.card + 6*e + 2 ∧
      ∀ a ∈ K \ B, k ≤ (outNeighbors D H a).card + 3*e + 1 := by
  obtain ⟨B,hb,hsize,hbz,good⟩ := h.discard ho deg cap
  let Y := U.image s
  let W := U ∩ Y
  let H := W ∪ B
  let K := H ∪ B.image s
  have wu : W ⊆ U := inter_subset_left
  have hy : H ⊆ Y := union_subset inter_subset_right (hb.trans sdiff_subset)
  have bu : B.image s ⊆ U := by
    intro w hw
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hw
    exact (good b hb').1
  have base : Packing.Base D K H B s := by
    refine ⟨subset_union_left,subset_union_right,?_,
      h.inj.mono (show (↑B : Set V) ⊆ ↑(Z.erase x) from fun _ hm => hbz hm),
      fun b hmem => (h.next b (hbz hmem)).2⟩
    ext z
    constructor
    · intro hz
      refine mem_sdiff.mpr ⟨mem_union_right _ hz,?_⟩
      obtain ⟨b,hm,rfl⟩ := mem_image.mp hz
      exact fun he => (good b hm).2 (hy he)
    · intro hz
      obtain ⟨hk,no⟩ := mem_sdiff.mp hz
      exact (mem_union.mp hk).resolve_left no
  have dis : Disjoint W B := disjoint_left.mpr fun _ hw hmem =>
    (mem_sdiff.mp (hb hmem)).2 (wu hw)
  have hw : H.card = W.card + B.card := card_union_of_disjoint dis
  have huw : (U ∪ Y).card + W.card = U.card + Y.card := card_union_add_card_inter _ _
  have hyw : (Y \ U).card + W.card = Y.card := by
    rw [show W = Y ∩ U from inter_comm _ _]
    exact card_sdiff_add_card_inter _ _
  have hyu : Y.card = U.card := h.image_size
  have hcount : 2*k ≤ (U ∪ Y).card + 2*e := h.overlap ho deg
  change (Y \ U).card ≤ _ at hsize
  have hs := base.size
  have yloss := card_sdiff_add_card_eq_card hy
  refine ⟨K,union_subset (hy.trans h.image_sub) (bu.trans (h.sub.trans (erase_subset _ _))),
    H,B,base,by omega,?_⟩
  intro a ha
  obtain ⟨ha,hnot⟩ := mem_sdiff.mp ha
  have au : a ∈ U := (mem_union.mp ha).elim
    (fun hm => wu ((mem_union.mp hm).resolve_right hnot)) (fun hm => bu hm)
  have : k ≤ (outNeighbors D Y a).card + e := deg _ au
  have := restrict_degree D a Y H
  omega

end Successors
end Jackson
