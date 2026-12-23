import Jackson.RootedAccess

/-!
# Exact nonroot indegrees in the minimum

Delete one incoming arc at a vertex with strict surplus. If x sends to
that vertex, delete its arc. This removes any opposite pair whose degree
requirement might otherwise be lost. Single-deletion access supplies the
replacement path from the root, and the arc minimum excludes the deletion.
-/

namespace Jackson.Rooted

variable {V : Type*} {G : V → V → Prop} {S : Finset V}
variable {r x a u v : V} {p q : List V} {n C D : ℕ}

def cut (G : V → V → Prop) (a v : V) : V → V → Prop :=
  fun i j => G i j ∧ (j = v → i ≠ a)

theorem uncut (hp : Path (cut G a v) S r x p) : Path G S r x p :=
  hp.change_arcs (fun _ _ _ _ _ h => h.1)

theorem cut_other (G : V → V → Prop) (S : Finset V) (a : V) (hne : u ≠ v) :
    inNeighbors (cut G a v) S u = inNeighbors G S u := by
  ext i
  simp [cut, hne]

theorem cut_base (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (hv : v ∈ S) (hvr : v ≠ r) (hvx : v ≠ x)
    (surplus : ∀ p, Path G S v r p → min D p.length < (inNeighbors G S v).card)
    (ha : a ∈ S) (har : a ≠ r) (e : G a v) (priority : G x v → a = x) :
    Base (cut G a v) S r x D := by
  classical
  have hav : v ≠ a := fun he => h.noLoop a ha (he ▸ e)
  have hxv : ¬ cut G a v x v := fun h => h.2 rfl (priority h.1).symm
  refine ⟨h.root, h.parent, h.distinct, ⟨h.edge, fun he => False.elim (hvr he.symm)⟩,
    fun h' => h.noBack h'.1, fun b hb e => h.only b hb e.1,
    by rw [cut_other G S a hvx.symm, h.two], fun b hb e => h.noLoop b hb e.1, ?_, ?_, ?_⟩
  · intro b hb c hc e e'
    rcases h.opposite b hb c hc e.1 e'.1 with ⟨he, hdeg⟩ | ⟨he, hdeg⟩
    · subst b
      have hcv : c ≠ v := fun he => hxv (he ▸ e)
      exact .inl ⟨rfl, by rw [cut_other G S a hcv]; exact hdeg⟩
    · subst c
      have hbv : b ≠ v := fun he => hxv (he ▸ e')
      exact .inr ⟨rfl, by rw [cut_other G S a hbv]; exact hdeg⟩
  · intro b p hbr hp
    by_cases he : b = v
    · subst b
      have eq : inNeighbors (cut G a v) S v = (inNeighbors G S v).erase a := by
        ext i
        simp only [mem_inNeighbors, Finset.mem_erase, cut, true_implies]
        exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
      rw [eq, Finset.card_erase_of_mem (mem_inNeighbors.mpr ⟨ha, e⟩)]
      have := surplus p (uncut hp)
      omega
    rw [cut_other G S a he]
    exact h.floor hbr (uncut hp)
  · intro b hb
    obtain ⟨q, hq⟩ := h.access hC ha har (Finset.mem_erase.mpr ⟨hav, hv⟩)
    have hq' : Path (cut G a v) (S.erase a) r v q :=
      hq.change_arcs (fun _ hi _ _ _ e => ⟨e, fun _ => (Finset.mem_erase.mp hi).1⟩)
    have reach : ∃ l, Path (cut G a v) S r v l := ⟨q, hq'.mono (Finset.erase_subset _ _)⟩
    obtain ⟨p, hp⟩ := h.reaches b hb
    apply hp.propagate (fun w => ∃ l, Path (cut G a v) S r w l) ⟨_, Path.singleton h.root⟩
      _ b hp.end_mem
    intro i _ j hj e _ hi
    by_cases he : j = v
    · exact he.symm ▸ reach
    obtain ⟨l, hl⟩ := hi
    exact hl.reach_snoc hj ⟨e, fun h => False.elim (he h)⟩

theorem Minimum.exact_degree (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (hv : v ∈ S) (hvr : v ≠ r) :
    ∃ p, Path G S v r p ∧ (inNeighbors G S v).card = min D p.length := by
  classical
  by_cases hvx : v = x
  · subst v
    have hh := (Path.singleton h.parent).snoc h.root h.edge (by simp [Ne.symm h.distinct])
    refine ⟨_, hh, ?_⟩
    rw [h.two]
    exact (min_eq_right h.lower).symm
  by_contra hn
  have surplus : ∀ p, Path G S v r p → min D p.length < (inNeighbors G S v).card :=
    fun p hp => lt_of_le_of_ne (h.floor hvr hp) (fun he => hn ⟨p, hp, he.symm⟩)
  have pick : ∃ a ∈ S, a ≠ r ∧ G a v ∧ (G x v → a = x) := by
    by_cases e : G x v
    · exact ⟨x, h.parent, h.distinct, e, fun _ => rfl⟩
    have hthree := h.toCounter.three hC hv hvr hvx
    obtain ⟨a, ha, hne⟩ := Finset.exists_mem_ne
      (show 1 < (inNeighbors G S v).card by omega) r
    obtain ⟨ha, ea⟩ := mem_inNeighbors.mp ha
    exact ⟨a, ha, hne, ea, fun e' => False.elim (e e')⟩
  obtain ⟨a, ha, har, e, priority⟩ := pick
  have base := cut_base h hC hv hvr hvx surplus ha har e priority
  let T := ancestors (cut G a v) S r
  have sub : T ⊆ S := fun _ h => (mem_ancestors.mp h).1
  have hc : Counter (cut G a v) T r x D n C :=
    ⟨base.trim, h.lower, h.upper, fun _ _ hp => h.short (uncut (hp.mono sub))⟩
  have heq : T.card = S.card := le_antisymm (Finset.card_le_card sub) (h.order hc)
  have hlt : arcs (cut G a v) T ⊂ arcs G S := by
    constructor
    · rintro ⟨i, j⟩ hij
      obtain ⟨⟨hi, hj⟩, he, _⟩ := mem_arcs.mp hij
      exact mem_arcs.mpr ⟨⟨sub hi, sub hj⟩, he⟩
    · intro hsub
      have hm := hsub (mem_arcs.mpr ⟨⟨ha, hv⟩, e⟩)
      exact (mem_arcs.mp hm).2.2 rfl rfl
  exact not_le_of_gt (Finset.card_lt_card hlt) (h.count hc heq)

theorem Minimum.four_return (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (hv : v ∈ S) (hvr : v ≠ r) (hfour : (inNeighbors G S v).card = 4) :
    ∃ t ∈ S, t ≠ v ∧ G v t ∧ G t x ∧ Path G S v r [v, t, x, r] := by
  obtain ⟨p, hp, he⟩ := h.exact_degree hC hv hvr
  have hl := h.toCounter.large hC
  have len : p.length = 4 := by omega
  obtain ⟨a, q, rfl, hq, ea, _⟩ := hp.unsnoc hvr
  have hax := h.only a hq.end_in ea
  subst a
  have hvx : v ≠ x := by
    rintro rfl
    have := h.two
    omega
  obtain ⟨t, l, rfl, htx, e, hno⟩ := hq.uncons hvx
  have htv : t ≠ v := fun he => hno (he ▸ htx.start_mem)
  have hle : l.length = 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    omega
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp htx.first
  cases w with
  | nil => simp at hle
  | cons i l =>
    have he : l = [] := by simpa using hle
    subst l
    have hix : i = x := Option.some.inj htx.last
    subst i
    exact ⟨t, htx.start_in, htv, e, List.isChain_pair.mp htx.chain, hp⟩

end Jackson.Rooted
