import Jackson.PrescribeCore
import Jackson.RootedOutside

/-! A failed degree test after merging gives the prescribed return
from y, long enough to contradict the other path. -/
namespace Jackson.Rooted
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B : Finset V}
    {r x y z e a b t v : V} {D n C : ℕ} {p : List V}

namespace Prescription
local notation "T" => insert r (insert x B)
local notation "M" => merge G x y a b

theorem violation (h : Prescription G S B r x y z e a b t D n C p) :
    ¬ Floor M T r D := by
  intro floor
  have hr : r ∈ T := mem_insert_self _ _
  have hx : x ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have old : ∀ i, i = a ∨ i = b → i ∈ B := fun _ hi =>
    hi.elim (fun he => he.symm ▸ h.left) (fun he => he.symm ▸ h.right)
  have four : ∀ i, M i x → 4 ≤ (inNeighbors M T i).card := by
    intro i ed
    have mem := old i (ed.resolve_left (fun hm => hm.2 rfl)).1
    have := h.minimum _ mem
    have := h.loss mem
    have := h.high
    omega
  have base : Base M T r x D := by
    refine ⟨hr,hx,h.distinct,.inl ⟨.inl h.edge,h.distinct.symm⟩,?_,h.one,h.pair,?_,?_,
      floor,h.merge_reaches⟩
    · intro ed
      exact h.toBlock.noR (old r (ed.resolve_left (fun hm => hm.2 rfl)).1)
    · intro i hi ed
      rcases ed with ⟨he,ne⟩ | ⟨he,eq⟩
      · exact h.noLoop _ (h.subT hi) (he.resolve_right fun he => ne he.1)
      exact h.toBlock.noX (eq ▸ old _ he)
    · intro i hi j hj ed rev
      by_cases ix : i = x
      · subst i
        exact .inl ⟨rfl,four _ rev⟩
      by_cases jx : j = x
      · subst j
        exact .inr ⟨rfl,four _ ed⟩
      have ij := (ed.resolve_right fun he => jx he.2).1.resolve_right (fun he => ix he.1)
      have ji := (rev.resolve_right fun he => ix he.2).1.resolve_right (fun he => jx he.1)
      exact False.elim ((h.opposite i (h.subT hi) j (h.subT hj) ij ji).elim
        (fun he => ix he.1) (fun he => jx he.1))
  have sub : ancestors M T r ⊆ T := fun _ hm => (mem_ancestors.mp hm).1
  have counter : Counter M (ancestors M T r) r x D n C := by
    refine ⟨base.trim,h.lower,h.upper,?_⟩
    intro w l hp
    obtain ⟨ht,off⟩ := mem_sdiff.mp h.route.start_in
    obtain ⟨_,_,hq,len⟩ := h.toBlock.merge_lift ht off h.firstEdge h.secondEdge (hp.mono sub)
    have := h.short hq
    omega
  have ys := (mem_field.mp h.toProfile.left_parent.1).1
  have lt : (T).card < S.card := card_lt_card ⟨h.subT,fun inv => h.outside (inv ys)⟩
  exact lt.not_ge ((h.order counter).trans (card_le_card sub))

theorem long (h : Prescription G S B r x y z e a b t D n C p) :
    ∃ q, Path G S y r (y :: q) ∧ D + 2 ≤ (y :: q).length ∧
      ∀ v ∈ q, v ∈ B ∨ v ∈ p ∨ v = x ∨ v = r := by
  by_contra no
  apply h.violation
  intro i l ir hl
  by_contra! fail
  by_cases ix : i = x
  · subst i
    rw [return_two h.one ir hl,h.pair] at fail
    exact (min_le_right D 2).not_gt fail
  have hi := (mem_insert.mp ((mem_insert.mp hl.start_in).resolve_left ir)).resolve_left ix
  obtain ⟨q,hq,len,inside⟩ := h.lift_return hi hl
  have old := h.floor ir hq
  have loss := h.loss hi
  have ed : G y i := by
    by_contra miss
    have sub : inNeighbors G S i ⊆ inNeighbors M T i := by
      intro w hw
      exact (mem_insert.mp (h.retain hi hw)).resolve_left
        (fun he => miss (he ▸ (mem_inNeighbors.mp hw).2))
    have := card_le_card sub
    omega
  obtain ⟨ys,yr,yx⟩ := mem_field.mp h.toProfile.left_parent.1
  have fresh : y ∉ q := by
    intro hy
    rcases inside _ hy with hb | hm | he | he
    · exact h.noy hb
    · exact h.avoids hm
    · exact yx he
    exact yr he
  exact no ⟨q,hq.cons ys ed fresh,by rw [List.length_cons]; omega,inside⟩

end Prescription

theorem Least.prescribe (h : Least G S B r x y z e D n C) (_hz : z ∈ rest S B r x y)
    (hb : 5 ≤ (inNeighbors G S e).card) (hp : Path G (rest S B r x y) t z p)
    (_ht : (inNeighbors G S t).card < D) (jt : 2 ≤ (inNeighbors G B t).card) :
    ∃ q, Path G S y r (y :: q) ∧ D + 2 ≤ (y :: q).length ∧
      ∀ v ∈ q, v ∈ B ∨ v ∈ p ∨ v = x ∨ v = r := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (inNeighbors G B t).card)
  obtain ⟨b,hb',ne⟩ := exists_mem_ne jt a
  obtain ⟨ha,ea⟩ := mem_inNeighbors.mp ha
  obtain ⟨hb',eb⟩ := mem_inNeighbors.mp hb'
  have pr : Prescription G S B r x y z e a b t D n C p :=
    ⟨h,hb,ha,hb',ne.symm,ea,eb,hp.mono (erase_subset _ _),
      fun hm => (mem_rest.mp (hp.inside y hm)).1 rfl⟩
  exact pr.long

end Jackson.Rooted
