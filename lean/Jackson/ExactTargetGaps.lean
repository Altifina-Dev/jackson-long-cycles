import Jackson.Component

/-! Section 3.2 and Lemma 8 with exactly the three exclusions in the
manuscript. Longer paths that rearrange the old vertices are allowed.
Positions on the real path are indexed from zero. -/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S : Finset V} {P : Frame}
  {x y u v : V} {p q : List V} {i j a b d : ℕ} {α β : V → ℕ}

/-- The three local extensions forbidden in Lemma 8. -/
structure NoExtension (G : V → V → Prop) (S : Finset V) (α β : V → ℕ)
    (u v : V) (p : List V) : Prop where
  insert : ∀ ⦃x y q⦄, Path G S x y q → List.Disjoint p q →
    ∀ i (hi : i < p.length) (hj : i+1 < p.length), G p[i] x → ¬ G y p[i+1]
  append : ∀ ⦃x y q⦄, Path G S x y q → List.Disjoint p q → G v x → β y ≠ β v
  prepend : ∀ ⦃x y q⦄, Path G S x y q → List.Disjoint p q → G y u → α x ≠ α u

/-- A path between charge maxima with only the local exclusions. -/
structure LocalDeletion (G : V → V → Prop) (S : Finset V) (P : Frame) where
  α : V → ℕ
  β : V → ℕ
  u : V
  v : V
  p : List V
  path : Path G S u v p
  len : p.length = P.m
  orient : Oriented G
  first : α u = P.a
  last : β v = P.b
  initial : ∀ x ∈ S, α x ≤ P.a
  terminal : ∀ x ∈ S, β x ≤ P.b
  cycle : ∀ ⦃r⦄, Cycle G S r → r.length ≤ P.N
  test : ∀ ⦃x y r⦄, Path G S x y r → 0 < α x → 0 < β y →
    α x + r.length + β y ≤ P.N + 1
  blocked : NoExtension G S α β u v p

theorem Charged.select_local (H : Charged G S α β d) (ho : Oriented G)
    (ha : 0 < a) (hb : 0 < b) (hi : ∀ x ∈ S, α x ≤ a) (hout : ∀ x ∈ S, β x ≤ b)
    (hp : Path G S x y p) (hx : α x = a) (hy : β y = b)
    (blocked : NoExtension G S α β x y p) :
    ∃ (F : Frame) (D : LocalDeletion G S F), D.p = p ∧ D.α = α ∧ D.β = β ∧
      F.a = a ∧ F.b = b ∧ F.N = 2*d := by
  have ht := H.test hp (by omega) (by omega)
  let F : Frame := ⟨p.length, a, b, p.length + a + b - 1, 2*d, hp.positive, ha, hb,
    by omega, by omega⟩
  let D : LocalDeletion G S F :=
    ⟨α, β, x, y, p, hp, rfl, ho, hx, hy, hi, hout, H.cycle, H.test, blocked⟩
  exact ⟨F, D, rfl, rfl, rfl, rfl, rfl, rfl⟩

namespace LocalDeletion

variable (D : LocalDeletion G S P)

open scoped Classical in
noncomputable def links (x : V) (hx : x ∈ S) : Contacts P where
  I := (range P.m).filter (fun i => ∃ h : i < D.p.length, G D.p[i] x)
  J := (range P.m).filter (fun j => ∃ h : j < D.p.length, G x D.p[j])
  α := D.α x
  β := D.β x
  hin := filter_subset _ _
  hout := filter_subset _ _
  ha := D.initial x hx
  hb := D.terminal x hx
  oriented := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨_, h⟩ := (mem_filter.mp hi).2
    obtain ⟨_, g⟩ := (mem_filter.mp hj).2
    exact D.orient h g

theorem mem_I (hx : x ∈ S) :
    i ∈ (D.links x hx).I ↔ ∃ h : i < D.p.length, G D.p[i] x := by
  classical
  simp only [links, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨D.len ▸ h.choose, h⟩⟩

theorem mem_J (hx : x ∈ S) :
    j ∈ (D.links x hx).J ↔ ∃ h : j < D.p.length, G x D.p[j] := by
  classical
  simp only [links, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨D.len ▸ h.choose, h⟩⟩

/-- All five comparisons and three exclusions used by the circle lemma. -/
theorem extensions (hq : Path G S x y q) (dis : List.Disjoint D.p q) :
    Extensions (D.links x (hq.inside x hq.start_mem)) (D.links y (hq.inside y hq.end_mem))
      q.length := by
  have ha : 0 < D.α D.u := D.first.symm ▸ P.ha
  have hb : 0 < D.β D.v := D.last.symm ▸ P.hb
  constructor
  · intro i hi j hj hji
    obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
    obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
    have := D.cycle (closing_cycle D.path hq dis hi hj ein eout hji)
    rw [List.length_append, List.length_drop, List.length_take_of_le hi] at this
    omega
  · intro i hi j hj hij
    obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
    obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
    have := D.test (spliced_path D.path hq dis hi hj ein eout hij) ha hb
    rw [D.first, D.last, List.length_append, List.length_append, List.length_take_of_le hi,
      List.length_drop, D.len] at this
    omega
  · intro i hi hy
    obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
    have ht := D.test ((prefix_path D.path hi).append hq ein
      (fun _ hw => dis (List.take_subset _ _ hw))) ha hy
    rw [D.first, List.length_append, List.length_take_of_le hi] at ht
    simpa only [links, Nat.succ_eq_add_one, Nat.add_assoc] using ht
  · intro j hj hx
    obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
    have ht := D.test (hq.append (suffix_path D.path hj) eout
      (fun _ hw hz => dis (List.drop_subset _ _ hz) hw)) hx hb
    rw [D.last, List.length_append, List.length_drop, D.len] at ht
    simpa only [links, Nat.succ_eq_add_one, Nat.add_assoc] using ht
  · exact D.test hq
  · intro i hi hj
    obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
    obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
    exact D.blocked.insert hq dis i hi hj ein eout
  · intro i hi he heq
    obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
    have last : D.p[i] = D.v := by
      have h := D.path.last
      rw [List.getLast?_eq_some_getLast D.path.ne_nil, List.getLast_eq_getElem] at h
      exact (D.path.nodup.getElem_inj_iff.mpr (show i = D.p.length - 1 by
        have := D.len
        omega)).trans (Option.some.inj h)
    rw [last] at ein
    exact D.blocked.append hq dis ein (heq.trans D.last.symm)
  · intro hj heq
    obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
    have first : D.p[0] = D.u := by
      have h := D.path.first
      rw [List.head?_eq_some_head D.path.ne_nil, List.head_eq_getElem] at h
      exact Option.some.inj h
    rw [first] at eout
    exact D.blocked.prepend hq dis eout (heq.trans D.first.symm)

variable [DecidableEq V]

theorem count_I (hx : x ∈ S) :
    (D.links x hx).I.card = (inNeighbors G D.p.toFinset x).card := by
  classical
  exact count_positions D.path.nodup (flip G x) (fun _ => D.mem_I hx)

theorem count_J (hx : x ∈ S) :
    (D.links x hx).J.card = (outNeighbors G D.p.toFinset x).card := by
  classical
  exact count_positions D.path.nodup (G x) (fun _ => D.mem_J hx)

noncomputable def increasedA (x : V) := D.α x + (inNeighbors G D.p.toFinset x).card

noncomputable def increasedB (x : V) := D.β x + (outNeighbors G D.p.toFinset x).card

def remainder := S \ D.p.toFinset

theorem mem_remainder : x ∈ D.remainder ↔ x ∈ S ∧ x ∉ D.p := by
  simp [remainder]

theorem sub : D.remainder ⊆ S := sdiff_subset

theorem disjoint (hq : Path G D.remainder x y q) : List.Disjoint D.p q :=
  fun _ hp h => (D.mem_remainder.mp (hq.inside _ h)).2 hp

/-- Lemma 8, including disjointness of all the indicated translates. -/
theorem gaps (hq : Path G D.remainder x y q) :
    Disjoint (shifts P.n (D.links x (D.sub hq.start_in)).B (gap P q.length))
      (D.links y (D.sub hq.end_in)).E :=
  (D.extensions (hq.mono D.sub) (D.disjoint hq)).gaps

theorem increased_test (hq : Path G D.remainder x y q) (hx : 0 < D.increasedA x)
    (hy : 0 < D.increasedB y) :
    D.increasedA x + q.length + D.increasedB y ≤ P.N + 1 := by
  have h := (D.extensions (hq.mono D.sub) (D.disjoint hq)).increased_test
  rw [D.count_I, D.count_J] at h
  exact h hx hy

theorem degree_sum (R : V → V → Prop) (x : V) :
    (outNeighbors R D.remainder x).card + (outNeighbors R D.p.toFinset x).card =
      (outNeighbors R S x).card := by
  have hs : outNeighbors R D.p.toFinset x ⊆ outNeighbors R S x := by
    intro z hz
    obtain ⟨hz, e⟩ := mem_outNeighbors.mp hz
    exact mem_outNeighbors.mpr ⟨D.path.inside _ (List.mem_toFinset.mp hz), e⟩
  have he : outNeighbors R D.remainder x =
      outNeighbors R S x \ outNeighbors R D.p.toFinset x := by
    ext z
    simp only [mem_outNeighbors, D.mem_remainder, mem_sdiff, List.mem_toFinset]
    tauto
  rw [he, card_sdiff_add_card_eq_card hs]

theorem indegree (x : V) : (inNeighbors G D.remainder x).card + D.increasedA x =
    (inNeighbors G S x).card + D.α x := by
  have h : (inNeighbors G D.remainder x).card + (inNeighbors G D.p.toFinset x).card =
      (inNeighbors G S x).card := D.degree_sum (flip G) x
  unfold increasedA
  omega

theorem outdegree (x : V) : (outNeighbors G D.remainder x).card + D.increasedB x =
    (outNeighbors G S x).card + D.β x := by
  have := D.degree_sum G x
  unfold increasedB
  omega

theorem restart (hp : Path G S x y p) (hx : 0 < D.α x) (hy : y ∈ D.remainder) :
    ∃ b r, 0 < D.increasedA b ∧ Path G D.remainder b y r := by
  rcases last_entry hp hy with ht | ⟨a, ha, hn, b, r, e, hr⟩
  · exact ⟨x, p, by unfold increasedA; omega, ht⟩
  · have ham : a ∈ D.p := by
      by_contra h
      exact hn (D.mem_remainder.mpr ⟨ha, h⟩)
    have hpos := card_pos.mpr (show (inNeighbors G D.p.toFinset b).Nonempty from
      ⟨a, mem_inNeighbors.mpr ⟨List.mem_toFinset.mpr ham, e⟩⟩)
    exact ⟨b, r, by unfold increasedA; omega, hr⟩

theorem stop_early (hp : Path G S x y p) (hx : x ∈ D.remainder) (hy : 0 < D.β y) :
    ∃ b r, 0 < D.increasedB b ∧ Path G D.remainder x b r := by
  rcases last_entry hp.reverse hx with ht | ⟨a, ha, hn, b, r, e, hr⟩
  · exact ⟨y, _, by unfold increasedB; omega, ht.reverse⟩
  · have ham : a ∈ D.p := by
      by_contra h
      exact hn (D.mem_remainder.mpr ⟨ha, h⟩)
    have hpos := card_pos.mpr (show (outNeighbors G D.p.toFinset b).Nonempty from
      ⟨a, mem_outNeighbors.mpr ⟨List.mem_toFinset.mpr ham, e⟩⟩)
    exact ⟨b, _, by unfold increasedB; omega, hr.reverse⟩

/-- Every requirement survives the deletion. -/
theorem charged (H : Charged G S D.α D.β d) (hn : P.N = 2*d) :
    Charged G D.remainder D.increasedA D.increasedB d := by
  constructor
  · intro x hx
    obtain ⟨a, p, ha, hp⟩ := H.starts x (D.sub hx)
    exact D.restart hp ha hx
  · intro x hx
    obtain ⟨b, p, hb, hp⟩ := H.stops x (D.sub hx)
    exact D.stop_early hp hx hb
  · exact fun _ hc => H.cycle (cycle_mono D.sub hc)
  · intro x y p hp hx hy
    rw [← hn]
    exact D.increased_test hp hx hy
  · intro x hx
    rw [D.indegree]
    exact H.indegree x (D.sub hx)
  · intro x hx hsmall
    rw [D.outdegree]
    exact H.outdegree x (D.sub hx) (by unfold increasedB at hsmall; omega)

end LocalDeletion
end Jackson.Circle
