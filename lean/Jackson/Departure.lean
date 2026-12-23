import Jackson.Basic
import Mathlib.Data.Nat.Find

/-! A last departure can be fixed before choosing the path to its tail.
Reversing the construction gives first contact with a cycle. -/

namespace Jackson

variable {V : Type*} {G : V → V → Prop} {S T : Finset V} {x y z : V} {p q : List V}

theorem Path.positive (hp : Path G S x y p) : 0 < p.length :=
  List.length_pos_iff.mpr hp.ne_nil

theorem Path.start_in (hp : Path G S x y p) : x ∈ S := hp.inside _ hp.start_mem

theorem Path.end_in (hp : Path G S x y p) : y ∈ S := hp.inside _ hp.end_mem

theorem Path.card_bound (hp : Path G S x y p) : p.length ≤ S.card := by
  classical
  rw [← List.toFinset_card_of_nodup hp.nodup]
  exact Finset.card_le_card fun a ha => hp.inside a (List.mem_toFinset.mp ha)

theorem Path.suffix (hp : Path G S x y (p ++ z :: q)) : Path G S z y (z :: q) where
  nodup := (List.nodup_append.mp hp.nodup).2.1
  chain := hp.chain.right_of_append
  inside v hv := hp.inside v (List.mem_append_right _ hv)
  first := rfl
  last := by
    have e := hp.last
    rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at e

/-- A shortest departure starts at its only visit to the prescribed set. -/
theorem Path.depart (hp : Path G S x y p) (hx : x ∈ T) :
    ∃ z ∈ T, ∃ l, Path G S z y (z :: l) ∧ ∀ v ∈ l, v ∉ T := by
  classical
  have hex : ∃ n : ℕ, ∃ z ∈ T, ∃ l, Path G S z y (z :: l) ∧ l.length = n := by
    obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
    exact ⟨_, x, hx, l, hp, rfl⟩
  obtain ⟨z, hz, l, hl, he⟩ := Nat.find_spec hex
  refine ⟨z, hz, l, hl, ?_⟩
  intro v hv ht
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hv
  have hsuf : Path G S v y (v :: t) :=
    Path.suffix (p := z :: s) hl
  have hmin := Nat.find_min' hex ⟨v, ht, t, hsuf, rfl⟩
  simp only [List.length_append, List.length_cons] at he
  omega

/-- Concatenation counts the shared vertex just once. -/
theorem Path.continueTo (hp : Path G S x y p) (hq : Path G S y z (y :: q))
    (dis : List.Disjoint p q) : Path G S x z (p ++ q) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hp.last
  refine ⟨List.nodup_append'.mpr ⟨hp.nodup, (List.nodup_cons.mp hq.nodup).2, dis⟩,
    hp.chain.append_overlap (l₂ := [y]) (l₃ := q) hq.chain (by simp), ?_, ?_, ?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim (hp.inside v) (fun h => hq.inside v (.tail _ h))
  · rw [List.head?_append_of_ne_nil _ hp.ne_nil]
    exact hp.first
  · rw [List.append_assoc]
    simpa using (show (l ++ y :: q).getLast? = some z by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hq.last)

def Departure (G : V → V → Prop) (T S : Finset V) (z y : V) : Prop :=
  ∀ ⦃x p⦄, Path G T x z p → ∃ q, Path G S x y q ∧ p.length ≤ q.length

theorem Path.lastDeparture (hp : Path G S x y p) (hx : x ∈ T) (sub : T ⊆ S) :
    ∃ z ∈ T, Departure G T S z y := by
  obtain ⟨z, hz, q, hq, avoid⟩ := hp.depart hx
  refine ⟨z, hz, ?_⟩
  intro v l hl
  have dis : List.Disjoint l q := fun a ha hb => avoid a hb (hl.inside a ha)
  exact ⟨_, (hl.mono sub).continueTo hq dis, by simp⟩

theorem Strong.lastDeparture (hs : Strong G S) (ht : T.Nonempty) (sub : T ⊆ S) (hy : y ∈ S) :
    ∃ z ∈ T, Departure G T S z y := by
  obtain ⟨x, hx⟩ := ht
  obtain ⟨p, hp⟩ := hs x (sub hx) y hy
  exact hp.lastDeparture hx sub

end Jackson
