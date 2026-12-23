import Jackson.ExactPacking
import Jackson.JoinRows

/-! Section 6.2. A packing given by disjoint paths and a packing given
by predecessors are equivalent, with the same starts and exact support.
The input to Lemma 19 may therefore be the paths themselves. -/

namespace Jackson

open Finset Packing Joining

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S H B K U : Finset V} {s f g : V → V} {L : V → List V} {k e M : ℕ} {a b : V}

namespace Joining.Family

omit [DecidableEq V] in
private theorem location (h : Family G U H L g) {x y : V} (hx : x ∈ H) (hy : y ∈ H)
    {i j : ℕ} (hi : i < (L x).length) (hj : j < (L y).length)
    (eq : (L x)[i] = (L y)[j]) : x = y ∧ i = j := by
  have same : x = y := by
    by_contra ne
    exact h.separate _ hx _ hy ne (List.getElem_mem hi) (eq.symm ▸ List.getElem_mem hj)
  subst y
  exact ⟨rfl, (h.paths _ hx).nodup.getElem_inj_iff.mp eq⟩

omit [DecidableEq V] in
private theorem first_entry (h : Family G U H L g) {u : V} (hu : u ∈ H) :
    (L u)[0]'(h.paths _ hu).positive = u := by
  have head := (h.paths _ hu).first
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (h.paths _ hu).positive] at head
  exact Option.some.inj head

/-- An arbitrary disjoint family supplies a valid predecessor map, and
its own paths follow that very map. The map is used only off H. -/
theorem predecessors (h : Family G U H L g) :
    ∃ f, Valid G H U f ∧ Rows G H U f L := by
  have exists_prev : ∀ z, ∃ a, z ∈ U \ H →
      ∃ u ∈ H, ∃ (i : ℕ) (hi : i+1 < (L u).length), (L u)[i] = a ∧ (L u)[i+1] = z := by
    intro z
    by_cases hz : z ∈ U \ H
    · obtain ⟨u, hu, mem⟩ := h.cover z (mem_sdiff.mp hz).1
      obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
      cases i with
      | zero =>
        have zu := eq.symm.trans (h.first_entry hu)
        exact ((mem_sdiff.mp hz).2 (zu.symm ▸ hu)).elim
      | succ i =>
        exact ⟨(L u)[i], fun _ => ⟨u, hu, i, hi, rfl, eq⟩⟩
    exact ⟨z, fun m => (hz m).elim⟩
  choose f prev using exists_prev
  have follows : ∀ u ∈ H, (L u).IsChain (fun x y => f y = x ∧ y ∉ H) := by
    intro u hu
    rw [List.isChain_iff_getElem]
    intro i hi
    have ns : (L u)[i+1] ∉ H := by
      intro hh
      have impossible := (h.location hu hh hi (h.paths _ hh).positive
        (h.first_entry hh).symm).2
      omega
    have mem := (h.paths _ hu).inside _ (List.getElem_mem hi)
    obtain ⟨v, hv, j, hj, left, right⟩ := prev _ (mem_sdiff.mpr ⟨mem, ns⟩)
    obtain ⟨rfl, idx⟩ := h.location hv hu hj hi right
    have same := Nat.succ.inj idx
    subst j
    exact ⟨left.symm, ns⟩
  have rows : Rows G H U f L := by
    refine ⟨fun u hu => ⟨_, h.paths u hu⟩, h.cover, ?_, follows⟩
    intro u hu v hv z zu zv
    by_contra ne
    exact h.separate _ hu _ hv ne zu zv
  refine ⟨f, ⟨⟨h.sub, ?_, ?_⟩, ?_⟩, rows⟩
  · intro z hz
    obtain ⟨u, hu, i, hi, left, right⟩ := prev z hz
    have hp := h.paths u hu
    have arc := List.isChain_iff_getElem.mp hp.chain i hi
    have inside := hp.inside _ (List.getElem_mem (show i < (L u).length by omega))
    exact ⟨left ▸ inside, by rw [left, right] at arc; exact arc⟩
  · intro x hx y hy eq
    obtain ⟨u, hu, i, hi, a, ax⟩ := prev x hx
    obtain ⟨v, hv, j, hj, b, by'⟩ := prev y hy
    obtain ⟨rfl, rfl⟩ := h.location hu hv (show i < (L u).length by omega)
      (show j < (L v).length by omega) (a.trans (eq.trans b.symm))
    exact ax.symm.trans by'
  intro C sub ne closed
  obtain ⟨x, hx⟩ := ne
  obtain ⟨u, hu, mem⟩ := h.cover x (mem_sdiff.mp (sub hx)).1
  have start : u ∉ C := fun hc => (mem_sdiff.mp (sub hc)).2 hu
  have path : Path (fun a b => f b = a ∧ b ∉ H) U u (g u) (L u) :=
    { h.paths _ hu with chain := follows u hu }
  have avoid := path.propagate (fun v => v ∉ C) start
    (fun _ _ b _ step _ no hb => no (step.1 ▸ closed b hb))
  exact avoid _ mem hx

end Joining.Family

omit [DecidableEq V] in
theorem Packing.Rows.family (h : Rows G H U f L) : ∃ g, Family G U H L g := by
  classical
  have last : ∀ u, ∃ v, u ∈ H → Path G U u v (L u) := by
    intro u
    by_cases hu : u ∈ H
    · obtain ⟨v, hp⟩ := h.paths u hu
      exact ⟨v, fun _ => hp⟩
    exact ⟨u, fun hx => (hu hx).elim⟩
  choose g ends using last
  exact ⟨g, ends, fun _ hu _ hv ne => h.disjoint hu hv ne, h.cover⟩

theorem Packing.valid_iff_paths :
    (∃ f, Valid G H U f) ↔ ∃ L g, Family G U H L g := by
  constructor
  · rintro ⟨f, valid⟩
    obtain ⟨L, rows⟩ := valid.rows
    exact ⟨L, rows.family⟩
  rintro ⟨L, g, family⟩
  obtain ⟨f, valid, _⟩ := family.predecessors
  exact ⟨f, valid⟩

/-- Lemma 19 in terms of actual paths. The original paths can be
singletons and need not agree with the original pairing. -/
theorem lemma19_paths (ho : Oriented G) (hs : Strong G S) (roots : Roots G S k a b)
    (pos : 1 ≤ M) (degree : ∀ v ∈ S, k+1 ≤ (outNeighbors G S v).card + M)
    (h : DegreeGroups G K H B s k e) (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (big : 10^18*(e+1) ≤ k)
    (wide : H ≠ B → 10^18*(e+1) ≤ (H \ B).card)
    (ku : K ⊆ U) (us : U ⊆ S) (init : Family G U H L g) (size : U.card + M ≤ 2*k) :
    ∃ z ∈ S \ U, ∃ P t, Family G (insert z U) H P t := by
  obtain ⟨f, valid, _⟩ := init.predecessors
  obtain ⟨z, hz, q, _, P, rows⟩ := lemma19 ho hs roots pos degree h full big wide ku us valid size
  exact ⟨z, hz, P, rows.family⟩

/-- Lemma 19 with the support written as the union of the vertex lists
and all paths taken in the original host. -/
theorem lemma19_explicit (ho : Oriented G) (hs : Strong G S) (roots : Roots G S k a b)
    (pos : 1 ≤ M) (degree : ∀ v ∈ S, k+1 ≤ (outNeighbors G S v).card + M)
    (h : DegreeGroups G K H B s k e) (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (big : 10^18*(e+1) ≤ k)
    (wide : H ≠ B → 10^18*(e+1) ≤ (H \ B).card)
    (paths : ∀ u ∈ H, ∃ t, Path G S u t (L u))
    (dis : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → List.Disjoint (L u) (L v))
    (support : vertices H L = U) (ku : K ⊆ U) (size : U.card + M ≤ 2*k) :
    ∃ z ∈ S \ U, ∃ P : V → List V, (∀ u ∈ H, ∃ t, Path G S u t (P u)) ∧
      (∀ u ∈ H, ∀ v ∈ H, u ≠ v → List.Disjoint (P u) (P v)) ∧
      vertices H P = insert z U := by
  have cover : ∀ x ∈ U, ∃ u ∈ H, x ∈ L u := by
    rw [← support]
    intro x hx
    obtain ⟨u, hu, mem⟩ := mem_biUnion.mp hx
    exact ⟨u, hu, List.mem_toFinset.mp mem⟩
  have us : U ⊆ S := by
    intro x hx
    obtain ⟨u, hu, mem⟩ := cover x hx
    obtain ⟨_, hp⟩ := paths _ hu
    exact hp.inside _ mem
  let t := fun u => (L u).getLast?.getD u
  have init : Family G U H L t := by
    refine ⟨?_, dis, cover⟩
    intro u hu
    obtain ⟨v, hp⟩ := paths _ hu
    rw [show t u = v by simp [t, hp.last]]
    refine { hp with inside := ?_ }
    intro x hx
    rw [← support]
    exact mem_biUnion.mpr ⟨u, hu, List.mem_toFinset.mpr hx⟩
  obtain ⟨z, hz, P, g, family⟩ :=
    lemma19_paths ho hs roots pos degree h full big wide ku us init size
  have sub : insert z U ⊆ S := insert_subset (mem_sdiff.mp hz).1 us
  refine ⟨z, hz, P, fun u hu => ⟨_, (family.paths u hu).mono sub⟩, family.separate, ?_⟩
  ext x
  simp only [vertices, mem_biUnion, List.mem_toFinset]
  exact ⟨fun ⟨u, hu, mem⟩ => (family.paths u hu).inside _ mem, family.cover x⟩

end Jackson
