import Jackson.RootedField

/-!
# Changing the two parents of x

The two senders in a proper source can replace the original parents of x.
Expanding either new arc through the complement lifts every path used in
the comparison. This forces the whole graph away from r,x to be strong.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S J T : Finset V}
variable {r x a b u v : V} {p q : List V} {n C D : ℕ}

def change (G : V → V → Prop) (x a b : V) : V → V → Prop :=
  fun i j => (G i j ∧ j ≠ x) ∨ ((i = a ∨ i = b) ∧ j = x)

omit [DecidableEq V] in
theorem change_old (hp : Path (change G x a b) T u v p) (hno : x ∉ p) :
    Path G T u v p :=
  hp.change_arcs (fun _ _ _ hm _ e =>
    (e.resolve_right (fun h => hno (h.2 ▸ hm))).1)

omit [DecidableEq V] in
/-- Every new arc into x can be expanded along an exterior path. Only
one expansion can be needed because the original path is simple. -/
theorem change_expand (sub : T ⊆ S)
    (expand : ∀ i, i = a ∨ i = b → ∃ w q, G i w ∧ Path G S w x q ∧
      ∀ z ∈ q, z ∈ T → z = x)
    (hp : Path (change G x a b) T u v p) (hne : u ≠ x) :
    ∃ l, Path G S u v l ∧ p.length ≤ l.length := by
  by_cases hm : x ∈ p
  case neg => exact ⟨p, (change_old hp hm).mono sub, le_rfl⟩
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
  obtain ⟨i, l, he, hl, e, hno⟩ := hp.through.unsnoc hne
  have hsl := List.append_cancel_right he
  subst l
  have hfirst := (change_old hl hno).mono sub
  have hlast : Path G S x v (x :: t) :=
    (hp.suffix.change_arcs (fun _ _ _ _ h e =>
      (e.resolve_right (fun he => h he.2)).1)).mono sub
  have hi := (e.resolve_left (fun h => h.2 rfl)).1
  obtain ⟨w, q, ei, hq, off⟩ := expand i hi
  have hd : List.Disjoint s q := by
    intro z hz hqz
    exact hno (off z hqz (hl.inside z hz) ▸ hz)
  have hd' : List.Disjoint (s ++ q) t := by
    intro z hz ht
    rcases List.mem_append.mp hz with hs | hqz
    · exact (List.nodup_append'.mp hp.nodup).2.2 hs (.tail _ ht)
    · have hzx := off z hqz (hp.suffix.inside z (.tail _ ht))
      exact hlast.nodup.notMem (hzx ▸ ht)
  refine ⟨_, (hfirst.append hq ei hd).continueTo hlast hd', ?_⟩
  have := hq.positive
  simp only [List.length_append, List.length_cons]
  omega

theorem FieldSource.expand (s : FieldSource G S J r x) (h : Aux G S r x D)
    (send : Sends G S J r x a) :
    ∃ w q, G a w ∧ Path G S w x q ∧ 2 ≤ q.length ∧
      ∀ z ∈ q, z ∈ insert r (insert x J) → z = x := by
  obtain ⟨w, hw, hwj, e⟩ := send
  obtain ⟨hws, hwr, hwx⟩ := mem_field.mp hw
  obtain ⟨q, hq⟩ := h.to_parent hws hwr
  refine ⟨w, q, e, hq.mono (Finset.erase_subset _ _), hq.two_vertices hwx, ?_⟩
  intro z hz hm
  have hzr := (Finset.mem_erase.mp (hq.inside z hz)).1
  have hm' := (Finset.mem_insert.mp hm).resolve_left hzr
  exact (Finset.mem_insert.mp hm').resolve_right (s.avoid hq hwj z hz)

theorem FieldSource.sender_degree (s : FieldSource G S J r x)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) (ha : a ∈ J)
    (send : Sends G S J r x a) : 4 ≤ (inNeighbors G S a).card := by
  obtain ⟨w, q, e, hq, len, off⟩ := s.expand h.toAux send
  have hax : a ≠ x := fun he => s.noparent (he ▸ ha)
  have har : a ≠ r := fun he => s.noroot (he ▸ ha)
  have hno : a ∉ q := fun hm =>
    hax (off a hm (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)))
  have hnr : r ∉ a :: q := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact har he.symm
    exact h.distinct (off _ hm (Finset.mem_insert_self _ _)).symm
  have hf := h.floor har ((hq.cons (s.sub ha) e hno).snoc h.root h.edge hnr)
  rw [List.length_append, List.length_cons, List.length_singleton] at hf
  have := h.toCounter.large hC
  omega

theorem FieldSource.full (s : FieldSource G S J r x)
    (h : Minimum G S r x D n C) (hC : 100 ≤ C) : J = fieldSet S r x := by
  have hjs : J ⊆ fieldSet S r x := fun v hv =>
    mem_field.mpr ⟨s.sub hv, fun e => s.noroot (e ▸ hv), fun e => s.noparent (e ▸ hv)⟩
  apply Finset.Subset.antisymm hjs
  intro v hv
  by_contra hn
  obtain ⟨a, ha, b, hb, hab, sa, sb⟩ := s.two_senders h hC ⟨v, hv, hn⟩
  let T := insert r (insert x J)
  let H := change G x a b
  have hr : r ∈ T := Finset.mem_insert_self _ _
  have hx : x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hT : J ⊆ T := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have sub : T ⊆ S := Finset.insert_subset_iff.mpr ⟨h.root,
    Finset.insert_subset_iff.mpr ⟨h.parent, s.sub⟩⟩
  have expand : ∀ i, i = a ∨ i = b → ∃ w q, G i w ∧ Path G S w x q ∧
      ∀ z ∈ q, z ∈ T → z = x := by
    intro i hi
    have send : Sends G S J r x i := hi.elim (fun e => e.symm ▸ sa) (fun e => e.symm ▸ sb)
    obtain ⟨w, q, e, hq, _, off⟩ := s.expand h.toAux send
    exact ⟨w, q, e, hq, off⟩
  have deg : ∀ i ∈ J, inNeighbors H T i = inNeighbors G S i := by
    intro i hi
    have hix : i ≠ x := fun e => s.noparent (e ▸ hi)
    ext z
    simp only [mem_inNeighbors]
    constructor
    · rintro ⟨hz, e⟩
      exact ⟨sub hz, (e.resolve_right (fun he => hix he.2)).1⟩
    rintro ⟨hz, e⟩
    refine ⟨?_, .inl ⟨e, hix⟩⟩
    rcases s.closed z hz i hi e with h | he | he
    · exact hT h
    · exact he.symm ▸ hx
    exact he.symm ▸ hr
  have heq : inNeighbors H T x = {a, b} := by
    ext i
    simp only [mem_inNeighbors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, e⟩
      exact (e.resolve_left (fun h => h.2 rfl)).1
    intro hi
    exact ⟨hT (hi.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)), .inr ⟨hi, rfl⟩⟩
  have two : (inNeighbors H T x).card = 2 := by rw [heq, Finset.card_pair hab]
  have hpar : ∀ i ∈ T, H i r → i = x := fun i hi e =>
    h.only i (sub hi) (e.resolve_right (fun he => h.distinct he.2.symm)).1
  have h4 : ∀ i ∈ T, H i x → 4 ≤ (inNeighbors H T i).card := by
    intro i hi e
    have hor := Finset.mem_insert.mp (heq ▸ mem_inNeighbors.mpr ⟨hi, e⟩ :
      i ∈ ({a, b} : Finset V))
    rcases hor with rfl | hm
    · rw [deg _ ha]
      exact s.sender_degree h hC ha sa
    have he := Finset.mem_singleton.mp hm
    subst i
    rw [deg _ hb]
    exact s.sender_degree h hC hb sb
  have reach : ∀ i ∈ J, ∃ l, Path H T r i l := by
    intro i hi
    obtain ⟨l, hl, _, off⟩ := s.long_approach h hC hi
    have hl' : Path G T r i l :=
      { hl with inside := fun z hz => (off z hz).elim (fun e => e.symm ▸ hr) (fun h => hT h) }
    refine ⟨l, hl'.change_arcs ?_⟩
    intro _ _ z hz _ e
    refine .inl ⟨e, ?_⟩
    intro he
    subst z
    exact (off x hz).elim h.distinct s.noparent
  have base : Base H T r x D := by
    refine ⟨hr, hx, h.distinct, .inl ⟨h.edge, h.distinct.symm⟩, ?_, hpar, two, ?_, ?_, ?_, ?_⟩
    · intro e
      rcases (e.resolve_left (fun h => h.2 rfl)).1 with he | he
      · exact s.noroot (he.symm ▸ ha)
      exact s.noroot (he.symm ▸ hb)
    · intro i hi e
      rcases e with ⟨e, _⟩ | ⟨he, he'⟩
      · exact h.noLoop i (sub hi) e
      have hij : i ∈ J := he.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
      exact s.noparent (he' ▸ hij)
    · intro i hi j hj e e'
      by_cases hix : i = x
      · subst i
        exact .inl ⟨rfl, h4 _ hj e'⟩
      by_cases hjx : j = x
      · subst j
        exact .inr ⟨rfl, h4 _ hi e⟩
      have ei := (e.resolve_right (fun he => hjx he.2)).1
      have ej := (e'.resolve_right (fun he => hix he.2)).1
      exact False.elim ((h.opposite i (sub hi) j (sub hj) ei ej).elim
        (fun h => hix h.1) (fun h => hjx h.1))
    · intro i l hir hl
      by_cases hix : i = x
      · subst i
        rw [return_two hpar hir hl, two]
        exact min_le_right _ _
      have hi := (Finset.mem_insert.mp
        ((Finset.mem_insert.mp hl.start_in).resolve_left hir)).resolve_left hix
      obtain ⟨q, hq, hlen⟩ := change_expand sub expand hl hix
      rw [deg _ hi]
      exact (min_le_min_left D hlen).trans (h.floor hir hq)
    · intro i hi
      rcases Finset.mem_insert.mp hi with he | hm
      · subst i
        exact ⟨_, Path.singleton hr⟩
      rcases Finset.mem_insert.mp hm with he | hi
      · subst i
        obtain ⟨l, hl⟩ := reach a ha
        exact hl.reach_snoc hx (.inr ⟨.inl rfl, rfl⟩)
      exact reach i hi
  have hsub : ancestors H T r ⊆ T := fun _ h => (mem_ancestors.mp h).1
  have hc : Counter H (ancestors H T r) r x D n C := by
    refine ⟨base.trim, h.lower, h.upper, ?_⟩
    intro w p hp
    obtain ⟨q, hq, hlen⟩ := change_expand sub expand (hp.mono hsub) h.distinct.symm
    exact (Nat.add_le_add_right (Nat.add_le_add_right hlen C) 40).trans (h.short hq)
  obtain ⟨hvs, hvr, hvx⟩ := mem_field.mp hv
  have hvT : v ∉ T := fun hm =>
    (Finset.mem_insert.mp hm).elim hvr (fun g => (Finset.mem_insert.mp g).elim hvx hn)
  have lt : T.card < S.card := Finset.card_lt_card ⟨sub, fun inv => hvT (inv hvs)⟩
  exact not_le_of_gt lt ((h.order hc).trans (Finset.card_le_card hsub))

theorem Minimum.field_strong (h : Minimum G S r x D n C) (hC : 100 ≤ C) :
    Strong G (fieldSet S r x) := by
  obtain ⟨J, hj⟩ := h.toBase.source
  rw [← hj.full h hC]
  exact hj.strong

end Jackson.Rooted
