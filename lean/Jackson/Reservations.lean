import Jackson.JoinSupply
import Jackson.Selection
import Mathlib.Data.Finset.Prod

/-! Disjoint arcs for the insertion step in §4.3. We test every ordered
pair of base vertices, including equal ends, before choosing the paths
that will need insertion. -/
namespace Jackson.Joining
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {B X T : Finset V}
  {S : Finset (V × V)} {b t r : ℕ}

def tails (S : Finset (V × V)) := S.image Prod.fst
def heads (S : Finset (V × V)) := S.image Prod.snd
def occupied (S : Finset (V × V)) := tails S ∪ heads S

structure Matching (G : V → V → Prop) (B : Finset V) (S : Finset (V × V)) : Prop where
  edges : ∀ p ∈ S, p.1 ∈ B ∧ p.2 ∈ B ∧ G p.1 p.2
  left : Set.InjOn (Prod.fst : V × V → V) ↑S
  right : Set.InjOn (Prod.snd : V × V → V) ↑S
  disjoint : Disjoint (tails S) (heads S)

noncomputable def candidates (G : V → V → Prop) (B T : Finset V) :=
  ((B \ T) ×ˢ (B \ T)).filter fun p => p.1 ≠ p.2 ∧ G p.1 p.2

def accepts (G : V → V → Prop) (test p : V × V) := G p.1 test.1 ∧ G test.2 p.2

theorem Matching.add (h : Matching G B S) {p : V × V}
    (hp : p ∈ candidates G B (occupied S)) :
    p ∉ S ∧ Matching G B (insert p S) := by
  obtain ⟨hm,ne,edge⟩ := mem_filter.mp hp
  obtain ⟨l,r⟩ := mem_product.mp hm
  obtain ⟨hl,fl⟩ := mem_sdiff.mp l
  obtain ⟨hr,fr⟩ := mem_sdiff.mp r
  have lf : ∀ a ∈ S, p.1 ≠ a.1 := by
    intro a ha e
    exact fl (mem_union_left _ (mem_image.mpr ⟨a,ha,e.symm⟩))
  have rf : ∀ a ∈ S, p.2 ≠ a.2 := by
    intro a ha e
    exact fr (mem_union_right _ (mem_image.mpr ⟨a,ha,e.symm⟩))
  refine ⟨fun ha => lf p ha rfl,?_,?_,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨hl,hr,edge⟩
    exact h.edges a ha
  · intro a ha c hc e
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with he | hc
    · exact he.symm
    · exact False.elim (lf c hc e)
    · subst c
      exact False.elim (lf a ha e.symm)
    · exact h.left ha hc e
  · intro a ha c hc e
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with he | hc
    · exact he.symm
    · exact False.elim (rf c hc e)
    · subst c
      exact False.elim (rf a ha e.symm)
    · exact h.right ha hc e
  · unfold tails heads
    rw [image_insert, image_insert]
    apply disjoint_left.mpr
    intro a ha hc
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with he | hc
    · exact ne he
    · exact fl (mem_union_right _ hc)
    · exact fr (mem_union_left _ (he ▸ ha))
    · exact disjoint_left.mp h.disjoint ha hc

theorem simultaneous_arcs (hne : B.Nonempty) (hb : 0 < b) (few : B.card * B.card ≤ 2^t)
    (plenty : ∀ T : Finset V, T.card ≤ 2*(4*b*t) → ∀ u ∈ B, ∀ v ∈ B,
      B.card * B.card ≤ b * ((candidates G B T).filter (accepts G (u,v))).card) :
    ∃ S : Finset (V × V), Matching G B S ∧ S.card = 4*b*t ∧
      ∀ u ∈ B, ∀ v ∈ B, t ≤ (S.filter (accepts G (u,v))).card := by
  have init : Matching G B ∅ := by
    constructor <;> simp [tails,heads]
  have step : ∀ S, Matching G B S → S.card < 4*b*t →
      ∃ pool : Finset (V × V), pool.Nonempty ∧ Selection.Frequent (B ×ˢ B) pool (accepts G) b ∧
        ∀ p ∈ pool, p ∉ S ∧ Matching G B (insert p S) := by
    intro S h hm
    have occ : (occupied S).card ≤ 2*(4*b*t) := by
      have l : (tails S).card ≤ S.card := card_image_le
      have r : (heads S).card ≤ S.card := card_image_le
      have := card_union_le (tails S) (heads S)
      unfold occupied
      omega
    let P := candidates G B (occupied S)
    have bound : P.card ≤ B.card * B.card := by
      rw [← card_product]
      exact card_le_card ((filter_subset _ _).trans (product_subset_product
        sdiff_subset sdiff_subset))
    refine ⟨P,?_,?_,fun p hp => h.add hp⟩
    · have pos := Nat.mul_pos (card_pos.mpr hne) (card_pos.mpr hne)
      obtain ⟨u,hu⟩ := hne
      have := pos.trans_le (plenty _ occ u hu u hu)
      exact (card_pos.mp (Nat.pos_of_mul_pos_left this)).mono (filter_subset _ _)
    · intro p hp
      obtain ⟨l,r⟩ := mem_product.mp hp
      exact bound.trans (plenty _ occ _ l _ r)
  obtain ⟨R,hr,sz,tests⟩ := Selection.simultaneous (Matching G B) init hb
    (by simpa only [card_product] using few : (B ×ˢ B).card ≤ 2^t) step
  exact ⟨R,hr,sz,fun u hu v hv => tests (u,v) (mem_product.mpr ⟨hu,hv⟩)⟩

/-- Relabel the chosen edges by their tails, retaining every slot count. -/
theorem supply_of_counts (hne : B.Nonempty) (hb : 0 < b) (few : B.card * B.card ≤ 2^t)
    (ht : r+1 ≤ t)
    (plenty : ∀ T : Finset V, T.card ≤ 2*(4*b*t) → ∀ u ∈ B, ∀ v ∈ B,
      B.card * B.card ≤ b * ((candidates G B T).filter (accepts G (u,v))).card)
    (missing : ∀ u ∈ B, (B.filter (fun v => ¬ G u v ∧ ¬ G v u)).card ≤ r+1)
    (attach : ∀ x ∈ X, ∀ T : Finset V, T.card ≤ 4 * (4*b*t + X.card) →
      ∃ a ∈ B \ T, ∃ z ∈ B \ T, a ≠ z ∧ G a x ∧ G x z)
    (connect : ∀ u ∈ B, ∀ v ∈ B, ∀ T : Finset V, T.card ≤ 4 * (4*b*t + X.card) →
      ∃ a ∈ B \ T, ∃ z ∈ B \ T, a ≠ z ∧ G u a ∧ G a z ∧ G z v) :
    Supply G B X := by
  obtain ⟨S,h,sz,tests⟩ := simultaneous_arcs hne hb few plenty
  let R := tails S
  have inv : ∀ x : V, ∃ y : V, ∀ p ∈ S, p.1 = x → p.2 = y := by
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact ⟨p.2, fun q hq eq => congrArg Prod.snd (h.left hq hp eq)⟩
    · exact ⟨x, fun p hp eq => False.elim (hx (mem_image.mpr ⟨p,hp,eq⟩))⟩
  choose f hf using inv
  have pair : ∀ x ∈ R, (x, f x) ∈ S := by
    intro x hx
    obtain ⟨⟨a,c⟩,hp,rfl⟩ := mem_image.mp hx
    have e : c = f a := hf _ _ hp rfl
    exact e ▸ hp
  have size : R.card = 4*b*t := (card_image_iff.mpr h.left).trans sz
  have hd : R.image f ⊆ heads S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_, pair x hx, rfl⟩
  have rn : R.Nonempty := card_pos.mp (by
    rw [size]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hb) (by omega))
  refine ⟨r,R,f,rn,?_,?_,?_,h.disjoint.mono_right hd,?_,missing,?_,?_,?_⟩
  · exact fun x hx => (h.edges _ (pair x hx)).1
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hd hz)
    exact (h.edges _ hp).2.1
  · exact fun x hx y hy e => congrArg Prod.fst (h.right (pair x hx) (pair y hy) e)
  · exact fun x hx => (h.edges _ (pair x hx)).2.2
  · intro u hu v hv
    let P := S.filter (accepts G (u,v))
    have pi : P ⊆ S := filter_subset _ _
    have same : (P.image Prod.fst).card = P.card :=
      card_image_iff.mpr (h.left.mono (show (↑P : Set (V × V)) ⊆ ↑S from fun _ hp => pi hp))
    apply (ht.trans (tests u hu v hv)).trans
    change P.card ≤ _
    rw [← same]
    apply card_le_card
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hm,hg⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ hm, hg.1, ?_⟩
    rw [← hf _ p hm rfl]
    exact hg.2
  · simpa only [size] using attach
  · simpa only [size] using connect

end Jackson.Joining
