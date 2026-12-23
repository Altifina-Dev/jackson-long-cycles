import Jackson.ExactDegree

namespace Jackson
open Finset Pruning
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H B K : Finset V} {s l : V → V} {d e : ℕ}

theorem DegreeGroups.parents (h : DegreeGroups G K H B s d e)
    (lab : Labels G K H B s l) {b : V} (hb : b ∈ B) :
    ∃ P ⊆ inNeighbors G K b, Set.InjOn l ↑P ∧
      (H = B → d ≤ P.card + 2*e) ∧ (H ≠ B → (H \ B).card ≤ P.card + e) := by
  have mono : ∀ F ⊆ K, inNeighbors G F b ⊆ inNeighbors G K b := by
    intro F sub x hx
    exact mem_inNeighbors.mpr ⟨sub (mem_inNeighbors.mp hx).1,(mem_inNeighbors.mp hx).2⟩
  rcases h.kind with ⟨eq,_,inc⟩ | ⟨ne,_,_,head,_⟩
  · have := inc b hb
    have := h.size
    have := h.base.size
    have := congrArg Finset.card eq
    refine ⟨_,mono (K \ H) sdiff_subset,?_,fun _ => by omega,fun he => (he eq).elim⟩
    have mate : ∀ x ∈ inNeighbors G (K \ H) b, x = s (l x) := by
      intro x hx
      obtain ⟨hk,hn⟩ := mem_sdiff.mp (mem_inNeighbors.mp hx).1
      obtain ⟨hi,he⟩ := lab.atVertex x hk
      exact (he.resolve_left (fun eq => hn (eq.symm ▸ hi))).2
    intro x hx y hy he
    exact (mate x hx).trans ((congrArg s he).trans (mate y hy).symm)
  refine ⟨_,mono (H \ B) (sdiff_subset.trans h.base.starts),?_,
    fun he => (ne he).elim,fun _ => head b hb⟩
  intro x hx y hy he
  rw [lab.atStart (mem_sdiff.mp (mem_inNeighbors.mp hx).1).1,
      lab.atStart (mem_sdiff.mp (mem_inNeighbors.mp hy).1).1] at he
  exact he

/-- All three conclusions of Proposition 15 on the remaining vertex set.
The last bound counts distinct labels, even if a pair has two parents of b. -/
structure GroupPaths (G : V → V → Prop) (K H B : Finset V) (s l : V → V)
    (t : ℕ) : Prop where
  lab : Labels G K H B s l
  circle : ∃ p, Cycle G K p ∧ p.length = K.card
  across : ∀ a ∈ K, ∀ b ∈ K, l a ≠ l b → ∃ p, Path G K a b p ∧ K.card ≤ p.length + 2
  back : ∀ b ∈ B, ∃ p, Path G K (s b) b p ∧ p.length = K.card
  parents : ∀ b ∈ B, ∃ P ⊆ inNeighbors G K b, Set.InjOn l ↑P ∧ t ≤ P.card

/-- The deletion set is arbitrary. Its cardinality is charged in the error. -/
theorem proposition15_paths (h : DegreeGroups G K H B s d e) (ho : Oriented G)
    (lab : Labels G K H B s l) (R : Finset V)
    (big : 10^18*(e+R.card+1) ≤ d)
    (wide : H ≠ B → 10^18*(e+R.card+1) ≤ (H \ B).card)
    (t : ℕ) (td : 4*t ≤ d) (tw : H ≠ B → 4*t ≤ (H \ B).card) :
    GroupPaths G (kept H B R s) (H \ R) (B \ R) s l t := by
  have := card_sdiff_add_card_inter (H \ B) R
  have := card_le_card (show (H \ B) ∩ R ⊆ R from inter_subset_right)
  have gr := h.restrict R (fun he => by have := wide he; omega)
  have ne : H \ R ≠ B \ R → H ≠ B := fun hn he => hn (by rw [he])
  have g := gr.profile (k := d+e+2*R.card) (F := 6*(e+R.card+1))
    (by omega) (by omega) (by have := gr.cap; omega) (by omega) (by omega)
    (fun he => by have := wide (ne he); rw [keep_W]; omega)
  have lab' := lab.restrict R
  refine ⟨lab',g.circuit ho,fun _ ha _ hb => lab'.different g ho (by omega) ha hb,
    fun _ hb => g.back ho hb,?_⟩
  intro b hb
  obtain ⟨P,sub,inj,pair,mix⟩ := gr.parents lab' hb
  refine ⟨P,sub,inj,?_⟩
  by_cases he : H \ R = B \ R
  · have := pair he
    omega
  have := wide (ne he)
  have := tw (ne he)
  have bound := mix he
  rw [keep_W] at bound
  omega

end Jackson
