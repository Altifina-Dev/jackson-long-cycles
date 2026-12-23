import Jackson.Meeting
import Jackson.Saving
import Mathlib.Data.Finset.Prod

/-!
# Rooted comparison graphs for unequal indegrees

The auxiliary graph has one parent x of the root and two parents of x.
First retain a route from the root to x, then keep just the ancestors of
the root. We allow opposite arcs incident with x in later comparisons,
provided the other endpoint has at least four parents.

All graphs use finite subsets of a common vertex type. The order and arc
minima range over the actual edge relations, not over path lengths alone.
-/

namespace Jackson

variable {V : Type*} {G H : V → V → Prop} {S T : Finset V}
variable {r x a b u v : V} {p q : List V} {n C D : ℕ}

theorem Path.unsnoc (hp : Path G S u v p) (hne : u ≠ v) :
    ∃ a q, p = q ++ [v] ∧ Path G S u a q ∧ G a v ∧ v ∉ q := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hp.last
  have hl : l ≠ [] := by
    rintro rfl
    exact hne (Option.some.inj hp.first).symm
  obtain ⟨s, a, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hl
  rw [List.concat_eq_append, List.append_assoc, List.singleton_append] at hp
  refine ⟨a, s ++ [a], by simp, hp.through, (List.isChain_append_cons_cons.mp hp.chain).2.1, ?_⟩
  have hd : List.Disjoint (s ++ [a]) [v] := by
    apply List.Nodup.disjoint
    simpa using hp.nodup
  exact fun hv => hd hv (by simp)

/-- Every vertex on a path to the root belongs to its ancestor set. -/
theorem Path.in_ancestors (hp : Path G S u r p) :
    Path G (ancestors G S r) u r p := by
  refine { hp with inside := ?_ }
  intro v hv
  obtain ⟨i, j, rfl⟩ := List.append_of_mem hv
  exact mem_ancestors.mpr ⟨hp.inside v hv, _, hp.suffix⟩

/-- An arbitrary path between ancestors stays in the ancestor set. -/
theorem Path.between_ancestors (hp : Path G S u v p) (hv : v ∈ ancestors G S r) :
    Path G (ancestors G S r) u v p := by
  obtain ⟨_, q, hq⟩ := mem_ancestors.mp hv
  refine { hp with inside := ?_ }
  intro w hw
  obtain ⟨i, j, rfl⟩ := List.append_of_mem hw
  exact mem_ancestors.mpr ⟨hp.inside w hw, hp.suffix.reach_append hq⟩

theorem Path.change_arcs (hp : Path G S u v p)
    (h : ∀ a ∈ S, ∀ b ∈ p, b ≠ u → G a b → H a b) :
    Path H S u v p := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  refine { hp with chain := hp.chain.imp_of_mem_tail_imp ?_ }
  intro a b ha hb e
  exact h a (hp.inside a ha) b (.tail _ hb) (fun he => hp.nodup.notMem (he ▸ hb)) e

theorem Path.two_vertices (hp : Path G S u v p) (hne : u ≠ v) : 2 ≤ p.length := by
  obtain ⟨_, q, rfl, hq, _, _⟩ := hp.unsnoc hne
  have := hq.positive
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem Path.same_ends (hp : Path G S u u p) : p = [u] := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  cases l with
  | nil => rfl
  | cons a t =>
    have h : (a :: t).getLast? = some u := by simpa using hp.last
    exact False.elim (hp.nodup.notMem (List.mem_of_mem_getLast? (by simp [h])))

namespace Rooted

def Floor (G : V → V → Prop) (S : Finset V) (r : V) (D : ℕ) : Prop :=
  ∀ ⦃v p⦄, v ≠ r → Path G S v r p → min D p.length ≤ (inNeighbors G S v).card

/-- The auxiliary conditions before restriction to the ancestors.
Only reachability from the root is needed to justify that restriction. -/
structure Base (G : V → V → Prop) (S : Finset V) (r x : V) (D : ℕ) : Prop where
  root : r ∈ S
  parent : x ∈ S
  distinct : x ≠ r
  edge : G x r
  noBack : ¬ G r x
  only : ∀ v ∈ S, G v r → v = x
  two : (inNeighbors G S x).card = 2
  noLoop : ∀ a ∈ S, ¬ G a a
  opposite : ∀ a ∈ S, ∀ b ∈ S, G a b → G b a →
    (a = x ∧ 4 ≤ (inNeighbors G S b).card) ∨ (b = x ∧ 4 ≤ (inNeighbors G S a).card)
  floor : Floor G S r D
  reaches : ∀ v ∈ S, ∃ p, Path G S r v p

structure Aux (G : V → V → Prop) (S : Finset V) (r x : V) (D : ℕ) : Prop
    extends Base G S r x D where
  strong : Strong G S

theorem parent_set (hv : v ∈ ancestors G S r) :
    inNeighbors G (ancestors G S r) v = inNeighbors G S v := by
  ext a
  simp only [mem_inNeighbors]
  exact ⟨fun h => ⟨(mem_ancestors.mp h.1).1, h.2⟩,
    fun h => ⟨parent_mem_ancestors h.1 hv h.2, h.2⟩⟩

theorem Base.trim (h : Base G S r x D) : Aux G (ancestors G S r) r x D := by
  have sub : ancestors G S r ⊆ S := fun _ h => (mem_ancestors.mp h).1
  have hr := self_mem_ancestors G h.root
  have hx := parent_mem_ancestors h.parent hr h.edge
  have reach : ∀ v ∈ ancestors G S r, ∃ p, Path G (ancestors G S r) r v p := by
    intro v hv
    obtain ⟨p, hp⟩ := h.reaches v (sub hv)
    exact ⟨p, hp.between_ancestors hv⟩
  refine ⟨⟨hr, hx, h.distinct, h.edge, h.noBack, fun v hv => h.only v (sub hv),
    by rw [parent_set hx, h.two], fun a ha => h.noLoop a (sub ha), ?_, ?_, reach⟩, ?_⟩
  · intro a ha b hb e e'
    rw [parent_set ha, parent_set hb]
    exact h.opposite a (sub ha) b (sub hb) e e'
  · intro v p hne hp
    rw [parent_set hp.start_in]
    exact h.floor hne (hp.mono sub)
  · intro a ha b hb
    obtain ⟨_, p, hp⟩ := mem_ancestors.mp ha
    obtain ⟨q, hq⟩ := reach b hb
    exact hp.in_ancestors.reach_append hq

theorem return_two (only : ∀ v ∈ S, G v r → v = x)
    (hne : x ≠ r) (hp : Path G S x r p) : p = [x, r] := by
  obtain ⟨a, q, rfl, hq, e, _⟩ := hp.unsnoc hne
  have he := only a hq.end_in e
  subst a
  rw [hq.same_ends]
  rfl

def thin (G : V → V → Prop) (r x a b : V) : V → V → Prop :=
  fun u v => G u v ∧ (v = r → u = x) ∧ (v = x → u = a ∨ u = b)

/-- Thinning at the root and its parent preserves every other indegree.
The retained path to x can replace any prefix of a path from the root. -/
theorem normalize (hor : Oriented G) (hs : Strong G S) (hsize : 2 ≤ S.card)
    (hr : r ∈ S) (hD : 2 ≤ D) (hf : Floor G S r D) :
    ∃ (H : V → V → Prop) (T : Finset V) (x : V),
      Aux H T r x D ∧ T ⊆ S ∧ ∀ u v, H u v → G u v := by
  classical
  obtain ⟨v, hv, hvr⟩ := Finset.exists_mem_ne hsize r
  obtain ⟨p, hp⟩ := hs v hv r hr
  obtain ⟨x, _, _, hprefix, ex, _⟩ := hp.unsnoc hvr
  have hx := hprefix.end_in
  have hxr : x ≠ r := fun e => hor ex (by rw [e] at ex ⊢; exact ex)
  obtain ⟨q, hq⟩ := hs r hr x hx
  obtain ⟨a, l, rfl, hl, ea, hxl⟩ := hq.unsnoc hxr.symm
  have htwo : 2 ≤ (inNeighbors G S x).card := by
    have hxret := (Path.singleton (G := G) hx).snoc hr ex (by simp [Ne.symm hxr])
    exact (le_min hD (by simp : 2 ≤ ([x] ++ [r]).length)).trans (hf hxr hxret)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne htwo a
  obtain ⟨hbs, eb⟩ := mem_inNeighbors.mp hb
  let H := thin G r x a b
  have sub : ∀ i j, H i j → G i j := fun _ _ h => h.1
  have eH : H x r := ⟨ex, fun _ => rfl, fun e => False.elim (hxr e.symm)⟩
  have only : ∀ i ∈ S, H i r → i = x := fun _ _ h => h.2.1 rfl
  have heq : inNeighbors H S x = {a, b} := by
    ext i
    simp only [mem_inNeighbors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2.2.2 rfl
    rintro (rfl | rfl)
    · exact ⟨hl.end_in, ea, fun e => False.elim (hxr e), fun _ => Or.inl rfl⟩
    exact ⟨hbs, eb, fun e => False.elim (hxr e), fun _ => Or.inr rfl⟩
  have hs2 : (inNeighbors H S x).card = 2 := by
    rw [heq, Finset.card_pair hba.symm]
  have hxreach : ∃ q, Path H S r x q := by
    have hl' : Path H S r a l := by
      apply hl.change_arcs
      intro i _ j hj hne e
      exact ⟨e, fun h => False.elim (hne h), fun h => False.elim (hxl (h ▸ hj))⟩
    exact ⟨_, hl'.snoc hx ⟨ea, fun e => False.elim (hxr e), fun _ => .inl rfl⟩ hxl⟩
  have base : Base H S r x D := by
    refine ⟨hr, hx, hxr, eH, fun e => hor ex e.1, only, hs2,
      fun _ _ e => hor e.1 e.1, fun _ _ _ _ e e' => False.elim (hor e.1 e'.1), ?_, ?_⟩
    · intro w q hwr hq
      by_cases hwx : w = x
      · subst w
        rw [return_two only hxr hq, hs2]
        exact min_le_right _ _
      have he : inNeighbors H S w = inNeighbors G S w := by
        ext i
        simp only [mem_inNeighbors, H, thin, hwr, hwx, false_implies, and_true]
      rw [he]
      exact hf hwr (hq.change_arcs (fun i _ j _ _ e => sub i j e))
    · intro w hw
      obtain ⟨q, hq⟩ := hs r hr w hw
      have hroot : ∃ l, Path H S r r l := ⟨_, Path.singleton hr⟩
      apply hq.propagate (fun i => ∃ l, Path H S r i l) hroot _ w hq.end_mem
      intro i _ j hj e _ hi
      by_cases hjr : j = r
      · exact hjr.symm ▸ hroot
      by_cases hjx : j = x
      · exact hjx.symm ▸ hxreach
      obtain ⟨l, hl⟩ := hi
      exact hl.reach_snoc hj ⟨e, fun h => False.elim (hjr h), fun h => False.elim (hjx h)⟩
  exact ⟨H, _, x, base.trim, fun _ h => (mem_ancestors.mp h).1, sub⟩

open scoped Classical in
noncomputable def arcs (G : V → V → Prop) (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun e => G e.1 e.2)

@[simp] theorem mem_arcs : (u, v) ∈ arcs G S ↔ (u ∈ S ∧ v ∈ S) ∧ G u v := by
  classical
  simp [arcs]

/-- The finite contradiction hypothesis in display rt:short. -/
structure Counter (G : V → V → Prop) (S : Finset V) (r x : V) (D n C : ℕ) : Prop
    extends Aux G S r x D where
  lower : 2 ≤ D
  upper : D ≤ n
  short : ∀ ⦃v p⦄, Path G S r v p → p.length + C + 40 ≤ 2 * D

/-- After minimizing order at all degrees in range, fix the chosen degree
and minimize the number of arcs. -/
structure Minimum (G : V → V → Prop) (S : Finset V) (r x : V) (D n C : ℕ) : Prop
    extends Counter G S r x D n C where
  order : ∀ ⦃H : V → V → Prop⦄ ⦃T u a t⦄, Counter H T u a t n C → S.card ≤ T.card
  count : ∀ ⦃H : V → V → Prop⦄ ⦃T u a⦄, Counter H T u a D n C → T.card = S.card →
    (arcs G S).card ≤ (arcs H T).card

theorem Counter.minimize {G : V → V → Prop} (h : Counter G S r x D n C) :
    ∃ H : V → V → Prop, ∃ T u a t, Minimum H T u a t n C := by
  classical
  have ho : ∃ m : ℕ, ∃ H : V → V → Prop, ∃ T u a t, Counter H T u a t n C ∧ T.card = m :=
    ⟨_, G, S, r, x, D, h, rfl⟩
  obtain ⟨H, T, u, a, t, hc, he⟩ := Nat.find_spec ho
  have ha : ∃ k : ℕ, ∃ F : V → V → Prop, ∃ U v b, Counter F U v b t n C ∧
      U.card = T.card ∧ (arcs F U).card = k := ⟨_, H, T, u, a, hc, rfl, rfl⟩
  obtain ⟨F, U, v, b, hf, he', hk⟩ := Nat.find_spec ha
  refine ⟨F, U, v, b, t, hf, ?_, ?_⟩
  · intro G' S' r' x' D' h'
    rw [he', he]
    exact Nat.find_min' ho ⟨_, _, _, _, _, h', rfl⟩
  · intro G' S' r' x' h' hcard
    rw [hk]
    exact Nat.find_min' ha ⟨_, _, _, _, h', hcard.trans he', rfl⟩

theorem Counter.large (h : Counter G S r x D n C) (hC : 100 ≤ C) : 60 < D := by
  have hroot := h.short (Path.singleton h.root)
  simp only [List.length_cons, List.length_nil] at hroot
  omega

theorem oriented_counter (hor : Oriented G) (hs : Strong G S) (hsize : 2 ≤ S.card)
    (hr : r ∈ S) (hD : 2 ≤ D) (hDn : D ≤ n) (hf : Floor G S r D)
    (short : ∀ ⦃v p⦄, Path G S r v p → p.length + C + 40 ≤ 2 * D) :
    ∃ H : V → V → Prop, ∃ T x, Counter H T r x D n C ∧ T ⊆ S := by
  obtain ⟨H, T, x, h, sub, arcs⟩ := normalize hor hs hsize hr hD hf
  refine ⟨H, T, x, ⟨h, hD, hDn, ?_⟩, sub⟩
  intro v p hp
  exact short ((hp.mono sub).change_arcs (fun i _ j _ _ e => arcs i j e))

/-- The exact finite interface with the descent. All auxiliary graphs
may use the same ambient type, including vertices outside the current set. -/
theorem estimate_of_no_minimum (hor : Oriented G)
    (exclude : ∀ (H : V → V → Prop) T u a t, Minimum H T u a t n C → False) :
    RootedEstimate G n (C + 40) := by
  intro S r D hs hsize hr hpos hDn hf
  by_contra hn
  have short : ∀ ⦃v p⦄, Path G S r v p → p.length + C + 40 ≤ 2 * D := by
    intro v p hp
    have h : ¬ 2 * D ≤ p.length + (C + 40) := fun h => hn ⟨v, p, hp, h⟩
    omega
  have hD : 2 ≤ D := by
    have h := short (Path.singleton hr)
    omega
  obtain ⟨H, T, x, hc, _⟩ := oriented_counter hor hs hsize hr hD hDn hf short
  obtain ⟨F, U, v, a, t, hm⟩ := hc.minimize
  exact exclude F U v a t hm

/-- A smaller oriented graph with the prescribed lift of root paths
contradicts the order minimum, even before its incoming arcs are thinned. -/
theorem Minimum.compare (h : Minimum G S r x D n C) {j : ℕ}
    (hdeg : 2 ≤ D - j) (hor : Oriented H) (hs : Strong H T) (ht : 2 ≤ T.card)
    (hlt : T.card < S.card) (hu : u ∈ T) (hf : Floor H T u (D - j))
    (lift : ∀ ⦃v p⦄, Path H T u v p →
      ∃ w q, Path G S r w q ∧ p.length + 2 * j ≤ q.length) : False := by
  have hDn : D - j ≤ n := (Nat.sub_le _ _).trans h.upper
  have short : ∀ ⦃v p⦄, Path H T u v p → p.length + C + 40 ≤ 2 * (D - j) := by
    intro v p hp
    obtain ⟨w, q, hq, hle⟩ := lift hp
    have := h.short hq
    omega
  obtain ⟨_, _, _, hc, hsub⟩ := oriented_counter hor hs ht hu hdeg hDn hf short
  exact (not_le_of_gt hlt) ((h.order hc).trans (Finset.card_le_card hsub))

end Rooted
end Jackson
