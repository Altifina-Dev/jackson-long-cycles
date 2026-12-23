import Jackson.Basic
import Mathlib.Data.Nat.Find

/-!
# A region with one outside parent

First take a minimal nonempty set closed under taking parents. The ancestors
of each of its vertices fill the whole set, so this gives a strong source.
Allowing one exceptional parent instead yields the region in Lemma de:access
of §2.3. After a deletion, the unreached vertices would give a smaller region.
-/

namespace Jackson

variable {V : Type*} {G : V → V → Prop} {S J : Finset V}
variable {u v x y z : V} {p : List V}

/-- An arc into the start of a path gives reachability, even if its tail
already occurs on the path. In that case take just the suffix. -/
theorem Path.reach_cons (hp : Path G S u v p) (hx : x ∈ S) (e : G x u) :
    ∃ q, Path G S x v q := by
  by_cases hm : x ∈ p
  · obtain ⟨l, r, rfl⟩ := List.append_of_mem hm
    have hs : List.Sublist (x :: r) (l ++ x :: r) := List.sublist_append_right _ _
    refine ⟨x :: r, hp.nodup.sublist hs, (List.isChain_split.mp hp.chain).2,
      fun w hw => hp.inside w (hs.subset hw), rfl, ?_⟩
    have hl := hp.last
    cases r <;> simpa using hl
  · exact ⟨_, hp.cons hx e hm⟩

theorem Path.reach_snoc (hp : Path G S u v p) (hx : x ∈ S) (e : G v x) :
    ∃ q, Path G S u x q := by
  obtain ⟨q, hq⟩ := hp.reverse.reach_cons hx e
  exact ⟨_, hq.reverse⟩

private theorem minimal_set (P : Finset V → Prop) (h : ∃ T, P T) :
    ∃ T, P T ∧ ∀ U, P U → U ⊆ T → U = T := by
  classical
  obtain ⟨T, ht⟩ := h
  have hcard : ∃ n : ℕ, ∃ U, P U ∧ U.card = n := ⟨_, T, ht, rfl⟩
  obtain ⟨U, hu, he⟩ := Nat.find_spec hcard
  refine ⟨U, hu, fun W hw hsub => Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [he]
  exact Nat.find_min' hcard ⟨W, hw, rfl⟩

open scoped Classical in
noncomputable def ancestors (G : V → V → Prop) (S : Finset V) (u : V) : Finset V :=
  S.filter (fun x => ∃ p, Path G S x u p)

@[simp] theorem mem_ancestors : x ∈ ancestors G S u ↔ x ∈ S ∧ ∃ p, Path G S x u p := by
  classical
  exact Finset.mem_filter

theorem self_mem_ancestors (G : V → V → Prop) (hu : u ∈ S) : u ∈ ancestors G S u :=
  mem_ancestors.mpr ⟨hu, _, Path.singleton hu⟩

theorem parent_mem_ancestors (hx : x ∈ S) (hz : z ∈ ancestors G S u) (e : G x z) :
    x ∈ ancestors G S u := by
  obtain ⟨_, p, hp⟩ := mem_ancestors.mp hz
  exact mem_ancestors.mpr ⟨hx, hp.reach_cons hx e⟩

/-- A strong source in any nonempty finite directed graph. -/
theorem exists_source (G : V → V → Prop) {S : Finset V} (hne : S.Nonempty) :
    ∃ J : Finset V, J.Nonempty ∧ J ⊆ S ∧ Strong G J ∧
      ∀ x ∈ S, ∀ z ∈ J, G x z → x ∈ J := by
  let P := fun J : Finset V => J.Nonempty ∧ J ⊆ S ∧
    ∀ x ∈ S, ∀ z ∈ J, G x z → x ∈ J
  have hs : P S := ⟨hne, fun _ h => h, fun _ h _ _ _ => h⟩
  obtain ⟨J, ⟨hj, hsub, hclosed⟩, hmin⟩ := minimal_set P ⟨S, hs⟩
  refine ⟨J, hj, hsub, ?_, hclosed⟩
  intro x hx y hy
  have ha : ancestors G J y ⊆ J := fun _ h => (mem_ancestors.mp h).1
  have hpa : P (ancestors G J y) := by
    refine ⟨⟨y, self_mem_ancestors G hy⟩, ha.trans hsub, ?_⟩
    intro w hw z hz e
    exact parent_mem_ancestors (hclosed w hw z (ha hz) e) hz e
  have hx' : x ∈ ancestors G J y := by rw [hmin _ hpa ha]; exact hx
  exact (mem_ancestors.mp hx').2

/-- Choosing the source among the ancestors keeps all its parents in
the source and gives a path to the specified target. -/
theorem exists_source_to (G : V → V → Prop) {S : Finset V} {u : V} (hu : u ∈ S) :
    ∃ J : Finset V, J.Nonempty ∧ J ⊆ S ∧ Strong G J ∧
      (∀ x ∈ S, ∀ z ∈ J, G x z → x ∈ J) ∧ ∀ z ∈ J, ∃ p, Path G S z u p := by
  obtain ⟨J, hj, hsub, hstrong, hclosed⟩ :=
    exists_source G (show (ancestors G S u).Nonempty from ⟨u, self_mem_ancestors G hu⟩)
  refine ⟨J, hj, fun _ h => (mem_ancestors.mp (hsub h)).1, hstrong, ?_,
    fun _ h => (mem_ancestors.mp (hsub h)).2⟩
  intro x hx z hz e
  exact hclosed x (parent_mem_ancestors hx (hsub hz) e) z hz e

/-- On a simple path the final vertex cannot send an arc of the path.
Thus no closure condition is needed for arcs out of the final vertex. -/
theorem Path.propagate (hp : Path G S u v p) (P : V → Prop) (h : P u)
    (step : ∀ a ∈ S, ∀ b ∈ S, G a b → a ≠ v → P a → P b) :
    ∀ z ∈ p, P z := by
  induction p generalizing u with
  | nil => simp
  | cons a t ih =>
    have ha : a = u := Option.some.inj hp.first
    subst u
    intro z hz
    rcases List.mem_cons.mp hz with he | hm
    · exact he.symm ▸ h
    cases t with
    | nil => simp at hm
    | cons b r =>
      have ht : Path G S b v (b :: r) :=
        ⟨(List.nodup_cons.mp hp.nodup).2, (List.isChain_cons_cons.mp hp.chain).2,
          fun w hw => hp.inside w (List.mem_cons_of_mem _ hw), rfl, by simpa using hp.last⟩
      have hne : a ≠ v := fun he => (List.nodup_cons.mp hp.nodup).1 (he.symm ▸ ht.end_mem)
      have hb := step a (hp.inside a hp.start_mem) b (ht.inside b ht.start_mem)
        (List.isChain_cons_cons.mp hp.chain).1 hne h
      exact ih ht hb z hm

theorem Path.avoids_region (hp : Path G S u y p) (hu : u ∉ J)
    (only : ∀ x ∈ S, ∀ z ∈ J, G x z → x ∈ J ∨ x = y) :
    ∀ z ∈ p, z ∉ J := by
  apply hp.propagate (fun w => w ∉ J) hu
  intro a ha b _ e hne hout hb
  exact (only a ha b hb e).elim hout hne

variable [DecidableEq V]

private def Candidate (G : V → V → Prop) (S : Finset V) (u : V) (J : Finset V) : Prop :=
  J.Nonempty ∧ J ⊆ S.erase u ∧
    ∃ y ∈ S, y ∉ J ∧ ∀ x ∈ S, ∀ z ∈ J, G x z → x ∈ J ∨ x = y

/-- In a minimal candidate the vertices unreached from the exceptional
parent after deleting a vertex would have only that vertex as outside parent. -/
private theorem after_deletion (hj : J ⊆ S.erase u)
    (hmin : ∀ U, Candidate G S u U → U ⊆ J → U = J)
    (only : ∀ x ∈ S, ∀ w ∈ J, G x w → x ∈ J ∨ x = y)
    (hz : z ∈ J) (hv : v ∈ J.erase z) :
    ∃ p, Path G (insert y (J.erase z)) y v p := by
  classical
  let R := insert y (J.erase z)
  let U := (J.erase z).filter (fun w => ¬ ∃ p, Path G R y w p)
  have hsub : U ⊆ J.erase z := Finset.filter_subset _ _
  have hsub' : U ⊆ J := hsub.trans (Finset.erase_subset z J)
  have hz' : z ∉ U := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
  by_contra hn
  have hU : Candidate G S u U := by
    refine ⟨⟨v, Finset.mem_filter.mpr ⟨hv, hn⟩⟩, hsub'.trans hj, z,
      (Finset.mem_erase.mp (hj hz)).2, hz', ?_⟩
    intro x hx w hw e
    have hwr : w ∈ R := Finset.mem_insert_of_mem (hsub hw)
    have hno : ¬ ∃ p, Path G R y x p := by
      rintro ⟨p, hp⟩
      exact (Finset.mem_filter.mp hw).2 (hp.reach_snoc hwr e)
    rcases only x hx w (hsub' hw) e with hxj | rfl
    · by_cases he : x = z
      · exact Or.inr he
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he, hxj⟩, hno⟩)
    · exact False.elim (hno ⟨_, Path.singleton (Finset.mem_insert_self _ _)⟩)
  exact hz' ((hmin U hU hsub').symm ▸ hz)

/-- Lemma de:access. The subset is strong, only the specified parent
enters it from the rest of the graph, and every approach from the old
target to this parent avoids the subset. The last condition is reachability
inside the reduced graph after any one deletion. -/
theorem exists_access (hstrong : Strong G S) (hu : u ∈ S) (hsize : 2 ≤ S.card) :
    ∃ (J : Finset V) (y : V), J.Nonempty ∧ J ⊆ S.erase u ∧ Strong G J ∧
      y ∈ S ∧ y ∉ J ∧ (∃ z ∈ J, G y z) ∧
      (∀ x ∈ S, ∀ z ∈ J, G x z → x ∈ J ∨ x = y) ∧
      (∀ p, Path G S u y p → ∀ v ∈ p, v ∉ J) ∧
      (∀ z ∈ J, ∀ v ∈ J.erase z, ∃ p, Path G (insert y (J.erase z)) y v p) := by
  have hinit : Candidate G S u (S.erase u) := by
    refine ⟨?_, fun _ h => h, u, hu, Finset.notMem_erase _ _, ?_⟩
    · apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hu]
      omega
    intro x hx _ _ _
    exact or_iff_not_imp_right.mpr (fun h => Finset.mem_erase.mpr ⟨h, hx⟩)
  obtain ⟨J, ⟨hne, hj, y, hy, hout, only⟩, hmin⟩ :=
    minimal_set (Candidate G S u) ⟨_, hinit⟩
  have huj : u ∉ J := fun h => (Finset.mem_erase.mp (hj h)).1 rfl
  refine ⟨J, y, hne, hj, ?_, hy, hout, ?_, only,
    fun _ hp => hp.avoids_region huj only,
    fun _ hz _ hv => after_deletion hj hmin only hz hv⟩
  · obtain ⟨T, ht, hsub, hst, hclosed⟩ := exists_source G hne
    have hc : Candidate G S u T := by
      refine ⟨ht, hsub.trans hj, y, hy, fun h => hout (hsub h), ?_⟩
      intro x hx z hz e
      exact (only x hx z (hsub hz) e).imp_left (fun h => hclosed x h z hz e)
    exact hmin T hc hsub ▸ hst
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨p, hp⟩ := hstrong u hu z (Finset.mem_erase.mp (hj hz)).2
    by_contra hn
    have hmiss : ∀ w ∈ p, w ∉ J := by
      apply hp.propagate (fun w => w ∉ J) huj
      intro a ha b _ e _ hna hb
      have he := (only a ha b hb e).resolve_left hna
      exact hn ⟨b, hb, he ▸ e⟩
    exact hmiss z hp.end_mem hz

end Jackson
