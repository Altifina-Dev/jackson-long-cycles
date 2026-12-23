import Jackson.SubstitutionLift
import Jackson.Access
import Mathlib.Combinatorics.Hall.Finite

/-!
The linkage used twice in Lemma gr:leave, derived from finite Hall.
The left side consists of the starts (possibly copies of one start)
and one copy of each nonreturn vertex. The right side is the exterior.
Matching a nonreturn vertex to itself allows it to remain unused.
-/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {V I : Type*} [DecidableEq V] {G : V → V → Prop}
  {B R : Finset V} {x y z : V} {p q : List V} {r : ℕ}

def Survives (G : V → V → Prop) (B R : Finset V) (x : V) (r : ℕ) : Prop :=
  ∀ F ⊆ B, F.card < r → ∃ y z p, G x y ∧ Path G (B \ F) y z p ∧ z ∈ R

structure Assignment (G : V → V → Prop) (B R : Finset V) (w : I → V) where
  f : I ⊕ ↥(B \ R) → V
  inj : Function.Injective f
  first : ∀ i, f (.inl i) ∈ B ∧ G (w i) (f (.inl i))
  move : ∀ u : ↥(B \ R), f (.inr u) ∈ B ∧ (f (.inr u) = u.val ∨ G u.val (f (.inr u)))

/-- A deficient Hall set would give a small separator. -/
theorem assignment [Fintype I] (w : I → V)
    (robust : ∀ i, Survives G B R (w i) (Fintype.card I)) :
    Nonempty (Assignment G B R w) := by
  let X := B \ R
  let choices : I ⊕ ↥X → Finset V :=
    Sum.elim (fun i => outNeighbors G B (w i)) (fun v => insert v.val (outNeighbors G B v.val))
  have hall (U : Finset (I ⊕ ↥X)) : U.card ≤ (U.biUnion choices).card := by
    let W := U.biUnion choices
    let A := X.filter (fun v => ∃ h : v ∈ X, Sum.inr (⟨v,h⟩ : ↥X) ∈ U)
    have sub : A ⊆ W := by
      intro v hv
      obtain ⟨h, hm⟩ := (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨_, hm, mem_insert_self _ _⟩
    have ws : W ⊆ B := by
      intro v hv
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
      cases i with
      | inl i => exact (mem_outNeighbors.mp hi).1
      | inr i =>
        rcases mem_insert.mp hi with rfl | hi
        · exact (mem_sdiff.mp i.property).1
        · exact (mem_outNeighbors.mp hi).1
    let L := univ.filter (fun i : I => Sum.inl i ∈ U)
    have count : U.card ≤ L.card + A.card := by
      let g : I ⊕ ↥X → I ⊕ V := Sum.map id Subtype.val
      have hinj : Function.Injective g := by
        intro u v he
        cases u <;> cases v <;> simp [g] at he ⊢ <;> exact_mod_cast he
      have cover : U.image g ⊆ L.image Sum.inl ∪ A.image Sum.inr := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        cases u with
        | inl i => exact mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hu⟩, rfl⟩)
        | inr i => exact mem_union_right _ (mem_image.mpr
            ⟨i.val, mem_filter.mpr ⟨i.property, i.property, hu⟩, rfl⟩)
      rw [← card_image_of_injective U hinj]
      exact (card_le_card cover).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le))
    by_contra hn
    change ¬ U.card ≤ W.card at hn
    have := card_sdiff_add_card_eq_card sub
    have hm : (W \ A).card < L.card := by omega
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < L.card by omega)
    have hi' := (mem_filter.mp hi).2
    have hF : W \ A ⊆ B := sdiff_subset.trans ws
    obtain ⟨y, z, p, e, hp, hz⟩ := robust i (W \ A) hF (hm.trans_le (card_le_univ _))
    have step (v) (hv : v ∈ B \ (W \ A)) (h : v ∈ W) : v ∈ A := by
      by_contra ha
      exact (mem_sdiff.mp hv).2 (mem_sdiff.mpr ⟨h, ha⟩)
    have init : y ∈ A := step _ hp.start_in
      (mem_biUnion.mpr ⟨_, hi', mem_outNeighbors.mpr ⟨(mem_sdiff.mp hp.start_in).1, e⟩⟩)
    have endA : z ∈ A := by
      apply hp.propagate (· ∈ A) init _ z hp.end_mem
      intro u _ v hv edge _ hu
      obtain ⟨h, hm⟩ := (mem_filter.mp hu).2
      exact step _ hv (mem_biUnion.mpr ⟨_, hm, mem_insert_of_mem
        (mem_outNeighbors.mpr ⟨(mem_sdiff.mp hv).1, edge⟩)⟩)
    exact (mem_sdiff.mp (mem_filter.mp endA).1).2 hz
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  refine ⟨f, inj, fun i => mem_outNeighbors.mp (mem (.inl i)), ?_⟩
  intro u
  rcases mem_insert.mp (mem (.inr u)) with he | hm
  · exact ⟨he.symm ▸ (mem_sdiff.mp u.property).1, .inl he⟩
  · obtain ⟨h, e⟩ := mem_outNeighbors.mp hm
    exact ⟨h, .inr e⟩

namespace Assignment

variable {w : I → V} (D : Assignment G B R w)

def Step (u v : V) : Prop := ∃ h : u ∈ B \ R, D.f (.inr ⟨u,h⟩) = v ∧ u ≠ v

theorem edge (e : D.Step x y) : G x y := by
  obtain ⟨h, rfl, hn⟩ := e
  exact (D.move ⟨x,h⟩).2.resolve_left hn.symm

theorem source (i : I) (e : D.Step x (D.f (.inl i))) : False := by
  obtain ⟨h, he, _⟩ := e
  exact Sum.inr_ne_inl (D.inj he)

theorem pred_unique (e : D.Step x z) (e' : D.Step y z) : x = y := by
  obtain ⟨h, he, _⟩ := e
  obtain ⟨h', he', _⟩ := e'
  exact congrArg Subtype.val (Sum.inr.inj (D.inj (he.trans he'.symm)))

theorem predecessor {i : I} (hp : Path D.Step B (D.f (.inl i)) z p) (hy : y ∈ p) :
    y = D.f (.inl i) ∨ ∃ u ∈ p, u ≠ z ∧ D.Step u y := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  cases j with
  | zero =>
    have he := hp.first
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at he
    exact .inl (Option.some.inj he)
  | succ j =>
    have hj' : j < p.length := by omega
    refine .inr ⟨p[j], List.getElem_mem hj', ?_, hp.chain.getElem j hj⟩
    have hl := hp.last
    have ht : p.length - 1 < p.length := by omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem ht] at hl
    rw [← Option.some.inj hl]
    exact fun h => (show j ≠ p.length - 1 by omega) (hp.nodup.getElem_inj_iff.mp h)

theorem exits (i : I) : ∃ z p, Path D.Step B (D.f (.inl i)) z p ∧ z ∈ R := by
  obtain ⟨p, ⟨z, hp⟩, best⟩ := Circle.longest_of_bounded
    (fun p => ∃ z, Path D.Step B (D.f (.inl i)) z p) List.length B.card
    ⟨_, _, Path.singleton (D.first i).1⟩ (by rintro _ ⟨_, h⟩; exact h.card_bound)
  refine ⟨z, p, hp, ?_⟩
  by_contra hn
  have hz : z ∈ B \ R := mem_sdiff.mpr ⟨hp.end_in, hn⟩
  let y := D.f (.inr ⟨z,hz⟩)
  have miss : y ∉ p := by
    intro hy
    rcases D.predecessor hp hy with he | ⟨u, _, hu, h⟩
    · exact Sum.inr_ne_inl (D.inj he)
    · obtain ⟨_, he, _⟩ := h
      exact hu (congrArg Subtype.val (Sum.inr.inj (D.inj he)))
  have e : D.Step z y := ⟨hz, rfl, fun he => miss (he ▸ hp.end_mem)⟩
  have := best _ ⟨_, hp.snoc (D.move ⟨z,hz⟩).1 e miss⟩
  simp at this

theorem disjoint {i j : I} (hp : Path D.Step B (D.f (.inl i)) x p)
    (hq : Path D.Step B (D.f (.inl j)) y q) (hne : i ≠ j) : List.Disjoint p q := by
  intro z hz hqz
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqz
  have hr := (Circle.prefix_path hq hk).reverse
  have hs : D.f (.inl j) ∈ p := by
    apply hr.propagate (· ∈ p) hz _ _ hr.end_mem
    intro a _ b _ e _ ha
    rcases D.predecessor hp ha with he | ⟨u, hu, _, hu'⟩
    · subst a
      exact False.elim (D.source i e)
    · exact D.pred_unique hu' e ▸ hu
  rcases D.predecessor hp hs with he | ⟨u, _, _, hu⟩
  · exact hne (Sum.inl.inj (D.inj he.symm))
  · exact D.source j hu

end Assignment

/-- The selected exterior paths include their first vertex after
the start and their last vertex in the return set. -/
structure Links (G : V → V → Prop) (B R : Finset V) (w : I → V) where
  first : I → V
  last : I → V
  path : I → List V
  initial : ∀ i, G (w i) (first i)
  valid : ∀ i, Path G B (first i) (last i) (path i)
  terminal : ∀ i, last i ∈ R
  dis : ∀ i j, i ≠ j → List.Disjoint (path i) (path j)

theorem links [Fintype I] (w : I → V) (robust : ∀ i, Survives G B R (w i) (Fintype.card I)) :
    Nonempty (Links G B R w) := by
  obtain ⟨D⟩ := assignment w robust
  choose z p hp hz using D.exits
  refine ⟨fun i => D.f (.inl i), z, p, fun i => (D.first i).2, ?_, hz,
    fun i j h => D.disjoint (hp i) (hp j) h⟩
  intro i
  exact ⟨(hp i).nodup, (hp i).chain.imp (fun _ _ h => D.edge h),
    (hp i).inside, (hp i).first, (hp i).last⟩

theorem bounded_returns {A : Finset V} (robust : ∀ x ∈ A, Survives G B R x r) :
    ∃ U ⊆ R, U.card ≤ A.card*r ∧ ∀ x ∈ A, Survives G B U x r := by
  have chooseLinks (x : A) : Nonempty (Links G B R (fun _ : Fin r => x.val)) :=
    links _ (fun _ => by rw [Fintype.card_fin]; exact robust _ x.property)
  let F (x : A) := (chooseLinks x).some
  let ends (x : A) := univ.image (F x).last
  let U := univ.biUnion ends
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, h⟩ := mem_biUnion.mp hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact (F x).terminal i
  · have le (x : A) (_ : x ∈ univ) : (ends x).card ≤ r := by
      exact card_image_le.trans (by simp)
    have h := card_biUnion_le.trans (sum_le_sum le)
    simpa only [sum_const_nat (fun _ _ => rfl), card_univ, Fintype.card_coe] using h
  · intro x hx M _ small
    let a : A := ⟨x,hx⟩
    let L := F a
    have intact : ∃ i, ∀ v ∈ L.path i, v ∉ M := by
      by_contra hn
      push Not at hn
      choose v hv hm using hn
      have inj : Function.Injective v := by
        intro i j he
        by_contra hne
        exact L.dis i j hne (hv i) (he.symm ▸ hv j)
      have le := card_le_card_of_injOn v (s := univ) (t := M)
        (fun i _ => hm i) inj.injOn
      rw [card_univ, Fintype.card_fin] at le
      omega
    obtain ⟨i, hi⟩ := intact
    have hp := L.valid i
    exact ⟨_, _, L.path i, L.initial i, { hp with
      inside := fun v h => mem_sdiff.mpr ⟨hp.inside v h, hi v h⟩ },
      mem_biUnion.mpr ⟨a, mem_univ _, mem_image_of_mem _ (mem_univ i)⟩⟩

end Jackson.Substitution
