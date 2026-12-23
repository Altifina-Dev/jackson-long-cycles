import Jackson.Splice
import Jackson.Departure

/-!
A spanning cycle of a component gives the family of consecutive openings.
For a singleton take its one-vertex path. The short comparison is obtained
by dropping the last vertex of a full opening.
-/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S A : Finset V} {P : Frame}
  {x y z : V} {p q : List V}

/-- One cut of a cyclic ordering of the component. -/
structure Tour (G : V → V → Prop) (A : Finset V) where
  x : V
  y : V
  p : List V
  path : Path G A x y p
  len : p.length = A.card
  close : 2 ≤ A.card → G y x

namespace Tour

theorem ext {T U : Tour G A} (h : T.p = U.p) : T = U := by
  obtain ⟨a, b, p, hp, _, _⟩ := T
  obtain ⟨c, d, q, hq, _, _⟩ := U
  change p = q at h
  subst q
  have := Option.some.inj (hp.first.symm.trans hq.first)
  have := Option.some.inj (hp.last.symm.trans hq.last)
  subst c d
  rfl

variable (T : Tour G A)

def reverse : Tour (flip G) A where
  x := T.y
  y := T.x
  p := T.p.reverse
  path := T.path.reverse
  len := by rw [List.length_reverse, T.len]
  close := T.close

theorem split_prefix {a b c : V} {l r : List V}
    (hp : Path G A a b (l ++ [c] ++ r)) : Path G A a c (l ++ [c]) := by
  refine ⟨(List.nodup_append.mp hp.nodup).1, hp.chain.left_of_append,
    fun v hv => hp.inside v (List.mem_append_left _ hv), ?_, by simp⟩
  have := hp.first
  rwa [List.head?_append_of_ne_nil _ (by simp)] at this

theorem prev_exists : ∃ U : Tour G A, U.x = T.y ∧
    (∃ l, T.p = l ++ [T.y] ∧ U.p = T.y :: l) ∧
    (2 ≤ A.card → ∃ q, Path G A T.x U.y q ∧ q.length = A.card - 1) := by
  obtain ⟨a, b, p, hp, hlen, hc⟩ := T
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp hp.last
  rcases List.eq_nil_or_concat l with rfl | ⟨s, c, rfl⟩
  · have he : b = a := Option.some.inj hp.first
    subst a
    refine ⟨⟨b, b, [b], hp, hlen, hc⟩, rfl, ⟨[], rfl, rfl⟩, ?_⟩
    simp at hlen
    omega
  · rw [List.concat_eq_append] at hp hlen
    have hc2 : 2 ≤ A.card := by simp only [List.length_append, List.length_cons] at hlen; omega
    have hpre := split_prefix hp
    have hcb : G c b := List.isChain_iff_forall_rel_of_append_cons_cons.mp hp.chain
      (l₁ := s) (l₂ := []) (by simp)
    have hne : b ∉ s ++ [c] := fun hm =>
      hp.nodup.disjoint hm (List.mem_singleton.mpr rfl)
    have hnew := hpre.cons (hp.inside b hp.end_mem) (hc hc2) hne
    refine ⟨⟨b, c, _, hnew, by simpa using hlen, fun _ => hcb⟩, rfl,
      ⟨s ++ [c], ?_, rfl⟩, fun _ => ⟨_, hpre, ?_⟩⟩
    · simp [List.concat_eq_append]
    · rw [List.length_append] at hlen
      simp [← hlen]

noncomputable def prev := T.prev_exists.choose

theorem prev_start : T.prev.x = T.y := T.prev_exists.choose_spec.1

theorem shorter (h : 2 ≤ A.card) :
    ∃ q, Path G A T.x T.prev.y q ∧ q.length = A.card - 1 :=
  T.prev_exists.choose_spec.2.2 h

theorem prev_onto : Function.Surjective (prev (G := G) (A := A)) := by
  intro T
  obtain ⟨U, _, ⟨l, hl, hu⟩, _⟩ := T.reverse.prev_exists
  let W : Tour G A := U.reverse
  refine ⟨W, ext ?_⟩
  obtain ⟨r, hr, hp⟩ := W.prev_exists.choose_spec.2.1
  change W.prev.p = W.y :: r at hp
  have hshape : W.p = l.reverse ++ [T.x] := by
    change U.p.reverse = _
    rw [hu, List.reverse_cons]
    rfl
  have he := congrArg List.reverse (hr.symm.trans hshape)
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_reverse, List.cons.injEq] at he
  rw [hp, he.1, ← List.reverse_reverse r, he.2]
  have := congrArg List.reverse hl
  change T.p.reverse.reverse = (l ++ [T.x]).reverse at this
  simpa using this.symm

theorem spans (hz : z ∈ A) : z ∈ T.p := by
  classical
  have he : T.p.toFinset = A := by
    apply eq_of_subset_of_card_le (fun _ hm => T.path.inside _ (List.mem_toFinset.mp hm))
    rw [List.toFinset_card_of_nodup T.path.nodup, T.len]
  exact List.mem_toFinset.mp (he.symm ▸ hz)

include T in
theorem start_at (hz : z ∈ A) : ∃ U : Tour G A, U.x = z := by
  have hm := T.spans hz
  obtain ⟨a, b, p, hp, hlen, hc⟩ := T
  change z ∈ p at hm
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hm
  rcases List.eq_nil_or_concat s with rfl | ⟨l, c, rfl⟩
  · have he : z = a := Option.some.inj hp.first
    exact ⟨⟨_, _, _, hp, hlen, hc⟩, he.symm⟩
  · rw [List.concat_eq_append] at hp hlen
    have hc2 : 2 ≤ A.card := by simp only [List.length_append, List.length_cons] at hlen; omega
    have hcz : G c z := List.isChain_iff_forall_rel_of_append_cons_cons.mp hp.chain
      (l₁ := l) (l₂ := t) (by simp)
    have hnew := hp.suffix.append (split_prefix hp) (hc hc2) hp.nodup.disjoint.symm
    exact ⟨⟨_, _, _, hnew, by simp only [← hlen, List.length_append, Nat.add_comm],
      fun _ => hcz⟩, rfl⟩

end Tour

variable [DecidableEq V] {D : Deletion G S P} {d : ℕ}

/-- The data supplied by a regular component of the remainder.
Here d denotes its common increased charge. -/
structure RegularContacts (D : Deletion G S P) (A : Finset V) (d : ℕ) : Prop where
  sub : A ⊆ D.remainder
  tour : Nonempty (Tour G A)
  positive : 0 < d
  size : A.card + 2 * d = P.N + 1
  initial : ∀ z ∈ A, D.increasedA z = d
  terminal : ∀ z ∈ A, D.increasedB z = d
  incoming : ∃ w ∈ D.p, ∃ z ∈ A, G w z
  outgoing : ∃ w ∈ D.p, ∃ z ∈ A, G z w

namespace RegularContacts

variable (C : RegularContacts D A d)
include C

theorem inS : A ⊆ S := C.sub.trans D.sub

theorem extensions (hp : Path G A x y p) :
    Extensions (D.links x (C.inS hp.start_in)) (D.links y (C.inS hp.end_in)) p.length :=
  D.extensions (hp.mono C.inS) (D.disjoint (hp.mono C.sub))

noncomputable def openings : Openings P (Tour G A) where
  x := fun t => D.links t.x (C.inS t.path.start_in)
  pred := Tour.prev
  onto := Tour.prev_onto
  q := A.card
  D := d
  positive := C.positive
  size := C.size
  initial := by
    intro t
    rw [D.count_I]
    exact C.initial _ t.path.start_in
  terminal := by
    intro t
    rw [D.count_J]
    exact C.terminal _ t.path.start_in
  single := fun t => C.extensions (Path.singleton t.path.start_in)
  full := by
    intro t
    have := C.extensions t.path
    rw [t.len] at this
    simpa only [Tour.prev_start] using this
  short := by
    intro h u v he
    subst v
    obtain ⟨q, hq, hl⟩ := u.shorter h
    have := C.extensions hq
    rw [hl] at this
    simpa only [Tour.prev_start] using this
  incoming := by
    obtain ⟨w, hw, z, hz, e⟩ := C.incoming
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨t, ht⟩ := C.tour.some.start_at hz
    exact ⟨t, i, (D.mem_I _).mpr ⟨hi, ht.symm ▸ e⟩⟩
  outgoing := by
    obtain ⟨w, hw, z, hz, e⟩ := C.outgoing
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    obtain ⟨t, ht⟩ := C.tour.some.start_at hz
    exact ⟨t, j, (D.mem_J _).mpr ⟨hj, ht.symm ▸ e⟩⟩

/-- Both old charges attain their maxima. The incoming and outgoing
arcs from the deleted path are exactly the indicated prefix and suffix. -/
theorem contacts (hz : z ∈ A) :
    D.α z = P.a ∧ D.β z = P.b ∧
    (∀ i (hi : i < D.p.length), G D.p[i] z ↔ i < d - P.a) ∧
    (∀ j (hj : j < D.p.length), G z D.p[j] ↔ P.m - (d - P.b) ≤ j) ∧
    0 < d - P.a ∧ 0 < d - P.b := by
  obtain ⟨t, rfl⟩ := C.tour.some.start_at hz
  obtain ⟨ha, hb, hi, hj, h1, h2⟩ := C.openings.contacts t
  change (D.links t.x (C.inS hz)).I = range (d - P.a) at hi
  change (D.links t.x (C.inS hz)).J = Ico (P.m - (d - P.b)) P.m at hj
  refine ⟨ha, hb, ?_, ?_, h1, h2⟩
  · intro i hit
    have h := D.mem_I (i := i) (C.inS hz)
    rw [hi, mem_range] at h
    exact ⟨fun e => h.mpr ⟨hit, e⟩, fun hlt => (h.mp hlt).choose_spec⟩
  · intro j hjt
    have h := D.mem_J (j := j) (C.inS hz)
    rw [hj, mem_Ico] at h
    exact ⟨fun e => (h.mpr ⟨hjt, e⟩).1,
      fun hle => (h.mp ⟨hle, D.len ▸ hjt⟩).choose_spec⟩

/-- An opening replaces the entire middle segment without changing
either end, so longest paths leave exactly the component order there. -/
theorem longest (hmax : ∀ ⦃r⦄, Path G S D.u D.v r → r.length ≤ P.m) :
    P.n = P.N ∧ P.m - (d - P.a) - (d - P.b) = A.card := by
  apply C.openings.longest
  intro t i hi j hj hij
  change i ∈ (D.links _ (C.inS t.path.start_in)).I at hi
  change j ∈ (D.links _ (C.inS t.prev.path.start_in)).J at hj
  obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
  obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
  rw [t.prev_start] at eout
  have h := hmax (spliced_path D.path (t.path.mono C.inS) (D.disjoint (t.path.mono C.sub))
    hi hj ein eout hij)
  rw [List.length_append, List.length_append, List.length_take_of_le hi, List.length_drop,
    t.len, D.len] at h
  exact h

end RegularContacts

end Jackson.Circle
