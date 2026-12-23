import Jackson.Basic
import Jackson.Opening

/-!
Deriving the inputs to the circle count from actual directed paths.
A maximality comparison is only used when the new path keeps all vertices
of the deleted path.
-/

namespace Jackson.Circle

open Finset

variable {V : Type*} {G : V → V → Prop} {S : Finset V} {P : Frame}
  {x y u v : V} {p q : List V} {i j : ℕ}

theorem prefix_path (hp : Path G S u v p) (hi : i < p.length) :
    Path G S u p[i] (p.take (i + 1)) where
  nodup := hp.nodup.sublist (List.take_sublist _ _)
  chain := hp.chain.take _
  inside z hz := hp.inside z (List.take_subset _ _ hz)
  first := by simp [List.head?_take, hp.first]
  last := by simp [List.getLast?_take, List.getElem?_eq_getElem hi]

theorem suffix_path (hp : Path G S u v p) (hi : i < p.length) :
    Path G S p[i] v (p.drop i) where
  nodup := hp.nodup.sublist (List.drop_sublist _ _)
  chain := hp.chain.drop _
  inside z hz := hp.inside z (List.drop_subset _ _ hz)
  first := by rw [List.head?_drop, List.getElem?_eq_getElem hi]
  last := by rw [List.getLast?_drop, ite_eq_right (by omega), hp.last]

theorem between_path (hp : Path G S u v p) (hi : i < p.length) (hj : j ≤ i) :
    Path G S p[j] p[i] ((p.take (i + 1)).drop j) := by
  have hj' : j < (p.take (i + 1)).length := by rw [List.length_take]; omega
  have h := suffix_path (prefix_path hp hi) hj'
  rwa [List.getElem_take] at h

theorem prefix_suffix_disjoint (h : p.Nodup) (hij : i ≤ j) :
    List.Disjoint (p.take i) (p.drop j) := by
  have hdis : List.Disjoint (p.take j) (p.drop j) :=
    List.Nodup.disjoint (by rw [List.take_append_drop]; exact h)
  intro w hw
  apply hdis
  have hsub := List.take_subset i (p.take j)
  rw [List.take_take, Nat.min_eq_left hij] at hsub
  exact hsub hw

theorem spliced_path (hp : Path G S u v p) (hq : Path G S x y q)
    (dis : List.Disjoint p q) (hi : i < p.length) (hj : j < p.length)
    (ein : G p[i] x) (eout : G y p[j]) (hij : i < j) :
    Path G S u v (p.take (i + 1) ++ q ++ p.drop j) := by
  apply ((prefix_path hp hi).append hq ein (fun _ hw => dis (List.take_subset _ _ hw))).append
    (suffix_path hp hj) eout
  exact List.disjoint_append_left.mpr ⟨prefix_suffix_disjoint hp.nodup hij,
    fun _ hw hz => dis (List.drop_subset _ _ hz) hw⟩

theorem closing_cycle (hp : Path G S u v p) (hq : Path G S x y q)
    (dis : List.Disjoint p q) (hi : i < p.length) (hj : j < p.length)
    (ein : G p[i] x) (eout : G y p[j]) (hji : j ≤ i) :
    Cycle G S ((p.take (i + 1)).drop j ++ q) := by
  refine ⟨_, _, (between_path hp hi hji).append hq ein ?_, eout⟩
  exact fun _ hw => dis (List.take_subset _ _ (List.drop_subset _ _ hw))

/-- The selected path from one charge maximum to the other.
The tests here refer exclusively to the original graph and charges. -/
structure Deletion (G : V → V → Prop) (S : Finset V) (P : Frame) where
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
  maximal : ∀ ⦃x y r⦄, Path G S x y r → α x = P.a → β y = P.b →
    (∀ z ∈ p, z ∈ r) → r.length ≤ P.m

namespace Deletion

variable (D : Deletion G S P)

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
  have hlen := D.len
  have hqpos := List.length_pos_iff.mpr hq.ne_nil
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
    have h := D.maximal (spliced_path D.path hq dis hi hj ein eout (by omega))
      D.first D.last (by
        intro z hz
        have hmem : z ∈ D.p.take (i + 1) ++ D.p.drop (i + 1) := by simpa
        simp only [List.mem_append] at hmem ⊢
        tauto)
    rw [List.length_append, List.length_append, List.length_take_of_le hi,
      List.length_drop] at h
    omega
  · intro i hi he heq
    obtain ⟨hi, ein⟩ := (D.mem_I _).mp hi
    have hp := (prefix_path D.path hi).append hq ein (fun _ hw => dis (List.take_subset _ _ hw))
    have h := D.maximal hp D.first heq (by
      intro z hz
      rw [he, ← D.len, List.take_length]
      exact List.mem_append_left _ hz)
    rw [List.length_append, List.length_take_of_le hi] at h
    omega
  · intro hj heq
    obtain ⟨hj, eout⟩ := (D.mem_J _).mp hj
    have hp := hq.append (suffix_path D.path hj) eout (fun _ hw hz => dis (List.drop_subset _ _ hz) hw)
    have h := D.maximal hp heq D.last (fun _ hz => List.mem_append_right _ hz)
    rw [List.length_append, List.length_drop] at h
    omega

end Deletion

section Losses

variable [DecidableEq V]

/-- Reindexing a set of lost neighbors by their positions in the path. -/
theorem count_positions {p : List V} (hp : p.Nodup) {I : Finset ℕ}
    (R : V → Prop) [DecidablePred R]
    (hI : ∀ i, i ∈ I ↔ ∃ h : i < p.length, R p[i]) :
    I.card = (p.toFinset.filter R).card := by
  have bnd (i) (hi : i ∈ I) : i < p.length := ((hI i).mp hi).choose
  refine card_bij (fun i hi => p[i]'(bnd i hi)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hit, hR⟩ := (hI i).mp hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hit), hR⟩
  · intro i hi j hj he
    exact hp.getElem_inj_iff.mp he
  · intro z hz
    obtain ⟨hz, hR⟩ := mem_filter.mp hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    exact ⟨i, (hI i).mpr ⟨hi, hR⟩, rfl⟩

namespace Deletion

variable (D : Deletion G S P)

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

end Deletion

end Losses

/-- Retain the suffix after the last visit outside T. -/
theorem last_entry {T : Finset V} (hp : Path G S x y p) (hy : y ∈ T) :
    Path G T x y p ∨ ∃ a ∈ S, a ∉ T ∧ ∃ b r, G a b ∧ Path G T b y r := by
  induction p generalizing x with
  | nil => exact False.elim (hp.ne_nil rfl)
  | cons u t ih =>
    have he : u = x := Option.some.inj hp.first
    subst x
    cases t with
    | nil =>
      have he : u = y := Option.some.inj hp.last
      subst y
      exact .inl (.singleton hy)
    | cons w r =>
      have ht : Path G S w y (w :: r) :=
        ⟨(List.nodup_cons.mp hp.nodup).2, (List.isChain_cons_cons.mp hp.chain).2,
         fun z hz => hp.inside z (List.mem_cons_of_mem _ hz), rfl, by simpa using hp.last⟩
      rcases ih ht with ht' | he
      · by_cases hu : u ∈ T
        · exact .inl (ht'.cons hu (List.isChain_cons_cons.mp hp.chain).1
            (List.nodup_cons.mp hp.nodup).1)
        · exact .inr ⟨u, hp.inside _ hp.start_mem, hu, w, _, (List.isChain_cons_cons.mp hp.chain).1,
            ht'⟩
      · exact .inr he

namespace Deletion

variable [DecidableEq V] (D : Deletion G S P)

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

end Deletion

end Jackson.Circle
