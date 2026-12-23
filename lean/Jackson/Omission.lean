import Jackson.Entrance

/-! The exception in the count of lost children in §4.2.
Here p records the vertices strictly before the first contact. -/
namespace Jackson.Search
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H J K : Finset V} {u v r y a : V} {p q l b : List V} {t : ℕ}

def Through (G : V → V → Prop) (J : Finset V) (u : V) (t : ℕ) : Prop :=
  ∃ z y, Path G J u y z ∧ G y u ∧ t ≤ z.length

def Omit (G : V → V → Prop) (J : Finset V) (p : List V) (t : ℕ) (u : V) : Prop :=
  ∃ l b, p = l ++ u :: b ∧ ¬Through G ((u :: b).toFinset ∪ J) u t

open scoped Classical
noncomputable def charged (G : V → V → Prop) (H J : Finset V) (p : List V) (t : ℕ)
    (v : V) := (outNeighbors G (H \ J) v).filter (fun u => ¬Omit G J p t u)

@[simp] theorem mem_charged :
    u ∈ charged G H J p t v ↔ u ∈ outNeighbors G (H \ J) v ∧ ¬Omit G J p t u :=
  mem_filter

omit [DecidableEq V] in
theorem Through.mono (h : Through G K u t) (sub : K ⊆ J) : Through G J u t := by
  obtain ⟨z,y,hp,e,sz⟩ := h
  exact ⟨z,y,hp.mono sub,e,sz⟩

omit [DecidableEq V] in
theorem attach (hp : Path G H y r (p ++ [r])) (hq : Path G H r a q)
    (dis : List.Disjoint p q) : Path G H y a (p ++ q) := by
  obtain ⟨m,rfl⟩ := List.head?_eq_some_iff.mp hq.first
  refine ⟨List.nodup_append'.mpr ⟨(List.nodup_append'.mp hp.nodup).1,hq.nodup,dis⟩,
    List.isChain_split.mpr ⟨hp.chain,hq.chain⟩,?_,?_,?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim
      (fun h => hp.inside _ (List.mem_append_left _ h)) (hq.inside v)
  · simpa using hp.first
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  exact hq.last

omit [DecidableEq V] in
theorem advance (hp : Entrance G H J y r (p ++ [r])) (hj : J ⊆ H)
    (hk : K ⊆ J) (hq : Entrance G J K r a (q ++ [a])) :
    Entrance G H K y a ((p ++ q) ++ [a]) := by
  rw [List.append_assoc]
  refine ⟨attach hp.toPath (hq.toPath.mono hj)
    (fun z hz hm => hp.early z hz (hq.inside z hm)),hq.target,?_⟩
  intro v hv hvk
  exact hq.only _ ((List.mem_append.mp hv).resolve_left (fun hm => hp.early _ hm (hk hvk))) hvk

theorem Omit.persist (h : Omit G J p t u) (hk : K ⊆ J)
    (hm : ∀ v ∈ q, v ∈ J) : Omit G K (p ++ q) t u := by
  obtain ⟨l,b,rfl,no⟩ := h
  refine ⟨l,b ++ q,by simp,fun long => no (long.mono ?_)⟩
  intro w hw
  rw [← List.cons_append, List.toFinset_append] at hw
  rcases mem_union.mp hw with hh | hh
  · exact (mem_union.mp hh).elim (mem_union_left _)
      (fun hq => mem_union_right _ (hm w (List.mem_toFinset.mp hq)))
  exact mem_union_right _ (hk hh)

theorem Omit.near (h : Omit G J p t u) (hp : Entrance G H J y r (p ++ [r]))
    (strong : Strong G J) (hv : v ∈ J) (edge : G v u) :
    u ∈ p.drop (p.length - t) := by
  obtain ⟨l,b,rfl,no⟩ := h
  obtain ⟨m,hm⟩ := strong r hp.target v hv
  let S := (u::b).toFinset ∪ J
  have suf : Path G H u r ((u::b) ++ [r]) := by
    rw [List.append_assoc,List.cons_append] at hp
    exact hp.toPath.suffix
  have inside : ∀ w ∈ ((u::b) ++ [r]), w ∈ S := by
    intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · exact mem_union_left _ (List.mem_toFinset.mpr hh)
    exact mem_union_right _ ((List.mem_singleton.mp hh).symm ▸ hp.target)
  have short : (u::b).length < t := by
    by_contra! long
    have hu : Path G S u r ((u::b) ++ [r]) := {suf with inside := inside}
    have hd : List.Disjoint (u::b) m := by
      intro w hw hm'
      exact hp.early w (List.mem_append_right _ hw) (hm.inside _ hm')
    exact no ⟨_,v,attach hu (hm.mono subset_union_right) hd,edge,by rw [List.length_append]; omega⟩
  have le : (l ++ u::b).length - t ≤ l.length := by rw [List.length_append]; omega
  rw [List.drop_append_of_le_length le]
  exact List.mem_append_right _ (List.mem_cons_self ..)

theorem lost (hp : Entrance G H J y r (p ++ [r])) (strong : Strong G J)
    (hv : v ∈ J) (t : ℕ) :
    (outNeighbors G (H \ J) v).card ≤ (charged G H J p t v).card + t := by
  have sub : outNeighbors G (H \ J) v ⊆ charged G H J p t v ∪
      (p.drop (p.length - t)).toFinset := by
    intro u hu
    by_cases h : Omit G J p t u
    · exact mem_union_right _ (List.mem_toFinset.mpr (h.near hp strong hv (mem_outNeighbors.mp hu).2))
    exact mem_union_left _ (mem_charged.mpr ⟨hu,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have h := List.toFinset_card_le (p.drop (p.length - t))
  rw [List.length_drop] at h
  omega

theorem charge_growth (hk : K ⊆ J) (hm : ∀ w ∈ q, w ∈ J) :
    charged G H K (p ++ q) t v ⊆ charged G H J p t v ∪ outNeighbors G (J \ K) v := by
  intro u hu
  obtain ⟨hu,no⟩ := mem_charged.mp hu
  obtain ⟨hh,e⟩ := mem_outNeighbors.mp hu
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hh
  by_cases hj : u ∈ J
  · exact mem_union_right _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨hj,hn⟩,e⟩)
  exact mem_union_left _ (mem_charged.mpr
    ⟨mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨hh,hj⟩,e⟩,fun h => no (h.persist hk hm)⟩)

theorem no_growth (hk : K ⊆ J.erase r) (hq : Entrance G J K r a (q ++ [a]))
    (no : ¬Through G J r t)
    (sink : ∀ w ∈ J.erase r, ∀ z ∈ K, G z w → w ∈ K) (hv : v ∈ K) :
    charged G H K (p ++ q) t v ⊆ charged G H J p t v := by
  have kj := hk.trans (erase_subset _ _)
  have hm : ∀ w ∈ q, w ∈ J := fun _ h => hq.inside _ (List.mem_append_left _ h)
  intro w hw
  rcases mem_union.mp (charge_growth kj hm hw) with h | h
  · exact h
  obtain ⟨hw',he⟩ := mem_outNeighbors.mp h
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hw'
  have eq : w = r := Classical.byContradiction fun ne =>
    hn (sink w (mem_erase.mpr ⟨ne,hj⟩) v hv he)
  subst w
  exfalso
  apply (mem_charged.mp hw).2
  cases q with
  | nil =>
    have eq : a = r := by simpa using hq.first
    exact (hn (eq ▸ hq.target)).elim
  | cons c q =>
    have eq : c = r := by simpa using hq.first
    subst c
    exact ⟨p,q,rfl,fun h => no (h.mono (union_subset
      (fun _ hx => hm _ (List.mem_toFinset.mp hx)) kj))⟩

end Jackson.Search
