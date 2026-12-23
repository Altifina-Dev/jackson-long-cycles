import Jackson.ExactTargetGaps

/-! Section 3.3. Apply the moving-opening count to any regularly charged
set with contacts in both directions. The three local exclusions suffice. -/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S A : Finset V} {P : Frame}
  {x y z : V} {p q : List V}

variable [DecidableEq V] {D : LocalDeletion G S P} {d : ℕ}

/-- The data supplied by a regular component of the remainder.
Here d denotes its common increased charge. -/
structure LocalRegularContacts (D : LocalDeletion G S P) (A : Finset V) (d : ℕ) : Prop where
  sub : A ⊆ D.remainder
  tour : Nonempty (Tour G A)
  positive : 0 < d
  size : A.card + 2 * d = P.N + 1
  initial : ∀ z ∈ A, D.increasedA z = d
  terminal : ∀ z ∈ A, D.increasedB z = d
  incoming : ∃ w ∈ D.p, ∃ z ∈ A, G w z
  outgoing : ∃ w ∈ D.p, ∃ z ∈ A, G z w

namespace LocalRegularContacts

variable (C : LocalRegularContacts D A d)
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

end LocalRegularContacts

/-- Lemma 9. A regular weak component needs no further maximality
hypothesis for the two contact intervals. The middle length uses
maximality just among paths with the same two endpoints. -/
theorem LocalDeletion.opening {k : ℕ} (D : LocalDeletion G S P)
    (hn : P.N = 2*d) (sub : A ⊆ D.remainder)
    (reg : Regular G A D.increasedA D.increasedB d k)
    (incoming : ∃ w ∈ D.p, ∃ z ∈ A, G w z)
    (outgoing : ∃ w ∈ D.p, ∃ z ∈ A, G z w) :
    (∀ z ∈ A, D.α z = P.a ∧ D.β z = P.b ∧
      (∀ i (hi : i < D.p.length), G D.p[i] z ↔ i < d-k-P.a) ∧
      (∀ j (hj : j < D.p.length), G z D.p[j] ↔ P.m - (d-k-P.b) ≤ j) ∧
      0 < d-k-P.a ∧ 0 < d-k-P.b) ∧
    ((∀ ⦃r⦄, Path G S D.u D.v r → r.length ≤ P.m) →
      P.n = P.N ∧ P.m - (d-k-P.a) - (d-k-P.b) = A.card) := by
  have pos := reg.positive
  have h : LocalRegularContacts D A (d-k) :=
    ⟨sub, reg.tour D.orient, by omega, by rw [reg.size]; omega,
      reg.initial, reg.terminal, incoming, outgoing⟩
  exact ⟨fun _ hz => h.contacts hz, h.longest⟩

end Jackson.Circle
