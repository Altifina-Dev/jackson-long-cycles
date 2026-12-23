import Jackson.Exterior
import Jackson.Packing

/-!
# Passing from the two entrances to packing

The search supplies paths after dropping one group. In the reversed graph
a short path from either root can exclude only its own contact group.
We use the weaker consequence that at most four vertices need to be avoided.
Discarding their groups costs at most eight more vertices.
-/
namespace Jackson
open Finset
variable {V : Type*} [DecidableEq V] {D G : V → V → Prop} {W S J K : Finset V}
  {α cost : V → ℕ} {u y : V} {k A C M e : ℕ} {label : V → V}

/-- Removing no group, or removing exactly the group of one contact. -/
def OneRemoval (K T : Finset V) (label : V → V) : Prop :=
  T ⊆ K ∧ (T = K ∨ ∃ a ∈ K, ∀ v, v ∈ T ↔ v ∈ K ∧ label v ≠ label a)

/-- Finite consequences needed from §4. The parameter P specifies which
additional group properties the finishing argument will consume. -/
structure Groups (D : V → V → Prop) (J K : Finset V) (label : V → V)
    (k e : ℕ) (P : Finset V → Prop) : Prop where
  sub : K ⊆ J
  size : 2 ≤ K.card
  exits : PairExits (flip D) K label
  robust : ∀ T, OneRemoval K T label →
    4*k + 16 ≤ 2*T.card + e ∧
    (∃ p, Cycle D T p ∧ p.length = T.card) ∧
    Crossings (flip D) T label (T.card-2) ∧
    Packing.LongContacts D T k ∧
    ∀ E : Finset V, E.card ≤ 4 → ∃ U ⊆ T, Disjoint E U ∧ T.card ≤ U.card + 8 ∧
      Packing.LongContacts D U k ∧ P U

/-- All inputs available before the original groups are grown. -/
structure ReadyForPacking (D : V → V → Prop) (J U : Finset V) (k M e : ℕ) : Prop where
  sub : U ⊆ J
  small : 100*e < k
  cost : M ≤ e
  order : U.card + M ≤ 2*k
  gap : 2*k + 1 ≤ U.card + M + e
  long : Packing.LongContacts D U k
  full : ∀ v ∈ U, k ≤ (outNeighbors D J v).card
  exterior : ∃ X ⊆ J \ U, X.card ≤ e ∧ ∀ p, Cycle D (J \ (U ∪ X)) p → p.length ≤ e

omit [DecidableEq V] in
theorem Window.root_pair (w : Window D J k M) :
    ∃ a b, Packing.Roots D J k a b := by
  obtain ⟨a,ha,b,hb,h⟩ := w.roots
  exact ⟨a,b,ha,hb,h⟩

omit [DecidableEq V] in
theorem Window.cycle_bound (w : Window D J k M) (sub : K ⊆ J)
    {p} (hc : Cycle D K p) : M + p.length ≤ 2*k := by
  obtain ⟨x,y,hp,hclose⟩ := hc
  exact w.ceiling p ⟨x,y,hp.mono sub,hclose⟩

theorem Access.prepare {P : Finset V → Prop}
    (a : Access G S J u y (k+1) (cost u)) (w : Window (flip G) J k (cost u))
    (h : Region G W α (k+1) A C S u cost) (hm : Minimal G W α (k+1) A C S)
    (hac : A ≤ C) (small : 100*e < k) (hc : cost u ≤ e)
    (gr : Groups (flip G) J K label k e P) :
    ∃ U, ReadyForPacking (flip G) J U k (cost u) e ∧ P U := by
  obtain ⟨T,ts,_,drop,ent⟩ := exists_two_entrances a.outside gr.sub gr.size a.after gr.exits
  have tj := ts.trans gr.sub
  obtain ⟨size,⟨p,hp,len⟩,cross,long,robust⟩ := gr.robust T ⟨ts,drop⟩
  have cap := w.cycle_bound tj hp
  let L := 2*(k+1) - (T.card - 2)
  have he : T.card-2 + L = 2*(k+1) := by unfold L; omega
  have hL : 2*L + 8 ≤ e := by omega
  obtain ⟨X,xs,xsize,ext⟩ := a.exterior h hm hac tj ent cross he (by omega)
  obtain ⟨b,c,roots⟩ := w.root_pair
  obtain ⟨E,es,full⟩ := roots.full_outside_contacts w.strong tj
    (card_pos.mp (by omega)) long
  obtain ⟨U,us,eu,loss,ul,prop⟩ := robust E es
  have le := card_le_card us
  refine ⟨U,⟨us.trans tj,small,hc,by omega,by omega,ul,?_,?_⟩,prop⟩
  · exact fun v hv => full v (us hv) (fun hve => disjoint_left.mp eu hve hv)
  · refine ⟨X ∪ (T \ U),?_,?_,?_⟩
    · exact union_subset (xs.trans (sdiff_subset_sdiff_right _ us)) (sdiff_subset_sdiff_left _ tj)
    · have := card_sdiff_add_card_eq_card us
      have := card_union_le X (T \ U)
      omega
    · intro q hq
      have eq : U ∪ (X ∪ (T \ U)) = T ∪ X := by
        ext z
        simp only [mem_union,mem_sdiff]
        have hus : z ∈ U → z ∈ T := fun hmem => us hmem
        tauto
      rw [eq] at hq
      have := ext q.reverse hq.reverse
      simp only [List.length_reverse] at this
      omega

end Jackson
