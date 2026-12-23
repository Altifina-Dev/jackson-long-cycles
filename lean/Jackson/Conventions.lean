import Jackson.ExactPaths
import Jackson.RootedGreedy

/-! Section 1. Order counts vertices. Reversing the relation preserves
cycle orders and exchanges the initial and final vertices of paths. -/
namespace Jackson
open Finset Rooted

variable {V : Type*} {G : V → V → Prop} {S A : Finset V} {x y : V} {d : ℕ}

theorem orderTo_self (G : V → V → Prop) (hx : x ∈ S) : orderTo G S x x = 1 := by
  obtain ⟨p,hp,eq,_⟩ := order_spec (G := G) ⟨_,Path.singleton hx⟩
  rw [← eq,hp.same_ends]
  rfl

theorem orderTo_reverse (hs : Strong G S) (hx : x ∈ S) (hy : y ∈ S) :
    orderTo (flip G) S y x = orderTo G S x y := by
  obtain ⟨p,hp,eq,_⟩ := order_spec (hs x hx y hy)
  obtain ⟨q,hq,eq',_⟩ := order_spec ⟨_,hp.reverse⟩
  have a := order_bound hp.reverse
  have b : q.reverse.length ≤ orderTo G S x y := order_bound hq.reverse
  rw [List.length_reverse] at a b
  omega

open scoped Classical in
noncomputable def circ (G : V → V → Prop) (S : Finset V) : ℕ :=
  if h : ∃ p, Cycle G S p then
    (longest_path (Cycle G S) S.card h
      (by rintro _ ⟨_,_,hp,_⟩; exact hp.card_bound)).choose.length
  else 0

theorem circ_spec (h : ∃ p, Cycle G S p) :
    ∃ p, Cycle G S p ∧ p.length = circ G S ∧ ∀ q, Cycle G S q → q.length ≤ p.length := by
  unfold circ
  rw [dite_eq_left h]
  let e := longest_path (Cycle G S) S.card h
    (by rintro _ ⟨_,_,hp,_⟩; exact hp.card_bound)
  exact ⟨_,e.choose_spec.1,rfl,e.choose_spec.2⟩

theorem circ_le : circ G S ≤ d ↔ ∀ p, Cycle G S p → p.length ≤ d := by
  constructor
  · intro le p hp
    obtain ⟨q,_,eq,max⟩ := circ_spec ⟨_,hp⟩
    exact (max _ hp).trans (eq.trans_le le)
  intro h
  by_cases ne : ∃ p, Cycle G S p
  · obtain ⟨p,hp,eq,_⟩ := circ_spec ne
    exact eq.symm.trans_le (h _ hp)
  rw [circ,dite_eq_right ne]
  exact Nat.zero_le _

theorem circ_zero : circ G S = 0 ↔ ¬ ∃ p, Cycle G S p := by
  constructor
  · rintro eq ⟨p,hp⟩
    have := circ_le.mp eq.le p hp
    obtain ⟨_,_,path,_⟩ := hp
    exact path.ne_nil (List.length_eq_zero_iff.mp (by omega))
  intro no
  rw [circ,dite_eq_right no]

theorem circ_reverse (G : V → V → Prop) (S : Finset V) : circ (flip G) S = circ G S := by
  apply le_antisymm
  · exact circ_le.mpr fun p hp => by
      simpa only [List.length_reverse] using (circ_le.mp (le_refl (circ G S)) _ hp.reverse)
  exact circ_le.mpr fun p hp => by
    simpa only [List.length_reverse] using (circ_le.mp (le_refl (circ (flip G) S)) _ hp.reverse)

variable [DecidableEq V]

noncomputable def ancestorsOf (G : V → V → Prop) (S A : Finset V) :=
  A.biUnion (ancestors G S)

theorem ancestorsOf_contains (G : V → V → Prop) (sub : A ⊆ S) : A ⊆ ancestorsOf G S A :=
  fun _ hx => mem_biUnion.mpr ⟨_,hx,self_mem_ancestors G (sub hx)⟩

theorem ancestorsOf_closed (hx : x ∈ S) (hy : y ∈ ancestorsOf G S A) (e : G x y) :
    x ∈ ancestorsOf G S A := by
  obtain ⟨v,hv,hm⟩ := mem_biUnion.mp hy
  exact mem_biUnion.mpr ⟨v,hv,parent_mem_ancestors hx hm e⟩

theorem GroupPaths.reverse_pair {H B : Finset V} {s l : V → V}
    (h : GroupPaths (flip G) S H B s l d) (hx : x ∈ B) :
    G (s x) x ∧ ∃ p, Path G S x (s x) p ∧ p.length = S.card := by
  obtain ⟨p,hp,eq⟩ := h.back x hx
  exact ⟨h.lab.base.edge x hx,_,hp.reverse,by rw [List.length_reverse,eq]⟩

end Jackson
