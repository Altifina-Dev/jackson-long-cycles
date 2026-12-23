import Jackson.Circle

/-!
Equality in the circle count. Moving an opening by one vertex gains
one position on the final translation. Its successor must be outside
the final union, or that union would be closed under taking successors.
-/

namespace Jackson.Circle

open Finset

/-- Two sets attaining equality in the translate bound. -/
structure Tight (n h : ℕ) (B E : Finset ℕ) : Prop where
  B_sub : B ⊆ range n
  E_sub : E ⊆ range n
  B_pos : B.Nonempty
  E_pos : E.Nonempty
  pos : 0 < h
  count : B.card + E.card + h = n + 1
  disj : Disjoint (shifts n B h) E

variable {n h k z : ℕ} {B E S T : Finset ℕ}

theorem insert_eq_of_one (hs : S ⊆ T) (hc : T.card ≤ S.card + 1)
    (ht : z ∈ T) (hz : z ∉ S) : insert z S = T := by
  apply eq_of_subset_of_card_le (insert_subset ht hs)
  rwa [card_insert_of_notMem hz]

namespace Tight

variable (H : Tight n h B E)
include H

theorem proper : ¬ range n ⊆ shifts n B h := shifts_proper H.E_sub H.E_pos H.disj

theorem sharp (hk : 0 < k) (hle : k ≤ h) :
    (shifts n B k).card + 1 = B.card + k := by
  have hp : ¬ range n ⊆ shifts n B k :=
    fun hs => H.proper (Subset.trans hs (shifts_incl hle))
  have := shifts_lower H.B_sub H.B_pos hp hk
  have := shifts_growth H.B_sub H.B_pos H.proper hle
  have := shifts_upper H.B_sub H.E_sub H.disj
  have := H.count
  omega

theorem cover (hz : z < n) : z ∈ shifts n B h ∨ z ∈ E := by
  have hc : shifts n B h ∪ E = range n := by
    apply eq_of_subset_of_card_le (union_subset (shifts_sub H.B_sub _) H.E_sub)
    rw [card_range, card_union_of_disjoint H.disj]
    have := H.sharp H.pos le_rfl
    have := H.count
    omega
  exact mem_union.mp (hc.symm ▸ mem_range.mpr hz : z ∈ shifts n B h ∪ E)

/-- Every beginning of a cyclic run in B belongs to E. -/
theorem first (hb : z ∈ B) (hz : z ∉ shifts n B 1) : z ∈ E := by
  rcases H.cover (mem_range.mp (H.B_sub hb)) with hs | he
  · have hh : 2 ≤ h := by
      have := H.pos
      by_contra hl
      exact hz (shifts_incl (by omega : h ≤ 1) hs)
    have hc : (B ∪ shifts n B 1).card ≤ (shifts n B 1).card + 1 := by
      rw [← shifts_card H.B_sub 1]
      have := H.sharp (by decide : 0 < 1 + 1) hh
      have := H.sharp (by decide : 0 < 1) H.pos
      omega
    have hsingle := insert_eq_of_one subset_union_right hc (mem_union_left _ hb) hz
    have hin : B ⊆ shifts n B h := by
      intro i hi
      have hmem : i ∈ insert z (shifts n B 1) := by
        rw [hsingle]
        exact mem_union_left _ hi
      rcases mem_insert.mp hmem with rfl | hi'
      · exact hs
      · exact shifts_incl H.pos hi'
    have hsub : shifts n B (h + 1) ⊆ shifts n B h := by
      have hc' := shifts_card H.B_sub h
      rw [union_eq_right.mpr hin] at hc'
      exact (eq_of_subset_of_card_le (shifts_mono h) hc'.le).symm.subset
    exact False.elim (H.proper (step_closed (shifts_sub H.B_sub _)
      (shifts_nonempty H.B_pos H.pos) fun _ hi => hsub (shifts_next (.inr hi))))
  · exact he

omit H in
/-- Every last position in a run of E belongs to B. -/
theorem last (H : Tight n (h + 1) B E) (he : z ∈ E) (hz : step n z ∉ E) :
    z ∈ B := by
  have hzn := mem_range.mp (H.E_sub he)
  have hs := (H.cover (step_lt hzn)).resolve_right hz
  obtain ⟨i, hi, heq⟩ := mem_image.mp hs
  have hin := mem_range.mp ((union_subset H.B_sub (shifts_sub H.B_sub h)) hi)
  obtain rfl := step_inj hin hzn heq
  exact (mem_union.mp hi).resolve_right (fun hs' =>
    disjoint_left.mp H.disj (shifts_mono _ hs') he)

omit H in
/-- If the final step adds z, it does not also cover the successor of z. -/
theorem last_gain (H : Tight n (h + 1) B E) (hh : 0 < h)
    (ht : z ∈ shifts n B (h + 1)) (hs : z ∉ shifts n B h) :
    step n z ∉ shifts n B (h + 1) := by
  have hc : (shifts n B (h + 1)).card ≤ (shifts n B h).card + 1 := by
    have := H.sharp H.pos le_rfl
    have := H.sharp hh (by omega)
    omega
  have hsingle := insert_eq_of_one (shifts_mono _) hc ht hs
  intro hnext
  apply H.proper
  apply step_closed (shifts_sub H.B_sub _) (shifts_nonempty H.B_pos H.pos)
  intro i hi
  rw [← hsingle] at hi
  rcases mem_insert.mp hi with rfl | hi'
  · exact hnext
  · exact shifts_next (.inr hi')

end Tight

/-- Compare two full openings and the intervening shorter path.
The endpoint sets E and T belong to the predecessor and the current
vertex. The single-step exclusion uses B and T at the same vertex. -/
theorem moving_opening (H : Tight n (h + 1) B E) (H' : Tight n (h + 1) S T)
    (hh : 0 < h) (short : Disjoint (shifts n S h) E)
    (single : Disjoint (shifts n B 1) T) (hb : z ∈ B) (he : z ∈ E) : z ∈ T := by
  have hzn := mem_range.mp (H.B_sub hb)
  rcases H'.cover hzn with ht | hT
  · have hnot := H'.last_gain hh ht (fun hs => disjoint_left.mp short hs he)
    have hnext := (H'.cover (step_lt hzn)).resolve_left hnot
    exact False.elim (disjoint_left.mp single (shifts_next (.inl hb)) hnext)
  · exact hT

/-- The full and shortened openings of one regular component.
The function pred records the end of each full opening. Only
surjectivity is needed from the cyclic order. -/
structure Openings (P : Frame) (V : Type*) where
  x : V → Contacts P
  pred : V → V
  onto : Function.Surjective pred
  q : ℕ
  D : ℕ
  positive : 0 < D
  size : q + 2 * D = P.N + 1
  initial : ∀ v, (x v).α + (x v).I.card = D
  terminal : ∀ v, (x v).β + (x v).J.card = D
  single : ∀ v, Extensions (x v) (x v) 1
  full : ∀ v, Extensions (x v) (x (pred v)) q
  short : 2 ≤ q → ∀ u v, pred u = v → Extensions (x u) (x (pred v)) (q - 1)
  incoming : ∃ v, (x v).I.Nonempty
  outgoing : ∃ v, (x v).J.Nonempty

variable {P : Frame} {V : Type*}

namespace Openings

variable (C : Openings P V)

theorem cardB (v : V) : (C.x v).B.card = C.D := by
  rw [Contacts.B_card, Nat.add_comm, C.initial]

theorem cardE (v : V) : (C.x v).E.card = C.D := by
  rw [Contacts.E_card, Nat.add_comm, C.terminal]

theorem nonemptyB (v : V) : (C.x v).B.Nonempty :=
  card_pos.mp ((C.cardB v).symm ▸ C.positive)

theorem nonemptyE (v : V) : (C.x v).E.Nonempty :=
  card_pos.mp ((C.cardE v).symm ▸ C.positive)

theorem one (v : V) : Disjoint (shifts P.n (C.x v).B 1) (C.x v).E := by
  have := (C.single v).gaps
  rwa [show gap P 1 = 1 by unfold gap; omega] at this

theorem twoD : 2 * C.D ≤ P.n := by
  obtain ⟨v, _⟩ := C.incoming
  have := shifts_count (C.x v).B_sub (C.x v).E_sub (C.nonemptyB v) (C.nonemptyE v)
    (C.one v) (by decide)
  rw [C.cardB, C.cardE] at this
  omega

theorem length_eq : gap P C.q + 2 * C.D = P.n + 1 := by
  have := P.test
  have := C.size
  have := C.twoD
  unfold gap
  omega

theorem tight (v : V) : Tight P.n (gap P C.q) (C.x v).B (C.x (C.pred v)).E := by
  refine ⟨(C.x v).B_sub, (C.x _).E_sub, C.nonemptyB v, C.nonemptyE _,
    gap_pos, ?_, (C.full v).gaps⟩
  rw [C.cardB, C.cardE]
  have := C.length_eq
  omega

theorem at_one (hl : gap P C.q = 1) (v : V) : Tight P.n 1 (C.x v).B (C.x v).E := by
  refine ⟨(C.x v).B_sub, (C.x v).E_sub, C.nonemptyB v, C.nonemptyE v,
    by decide, ?_, C.one v⟩
  rw [C.cardB, C.cardE]
  have := C.length_eq
  omega

theorem at_succ (hl : gap P C.q = h + 1) (v : V) :
    Tight P.n (h + 1) (C.x v).B (C.x (C.pred v)).E := by
  rw [← hl]
  exact C.tight v

theorem shared (hl : gap P C.q = h + 1) (hh : 0 < h) (v : V)
    (hb : z ∈ (C.x v).B) (he : z ∈ (C.x (C.pred v)).E) : z = 0 := by
  obtain ⟨u, hu⟩ := C.onto v
  have ht := C.at_succ hl u
  rw [hu] at ht
  have hq : 2 ≤ C.q := by unfold gap at hl; omega
  have hshort := (C.short hq u v hu).gaps
  rw [show gap P (C.q - 1) = h by unfold gap at hl ⊢; omega] at hshort
  exact (C.x v).common_zero hb
    (moving_opening (C.at_succ hl v) ht hh hshort (C.one v) hb he)

/-- A run can begin only at the shared place. -/
theorem first_zero (v : V) (hb : z ∈ (C.x v).B) (hz : z ∉ shifts P.n (C.x v).B 1) :
    z = 0 := by
  by_cases hl : gap P C.q = 1
  · exact (C.x v).common_zero hb ((C.at_one hl v).first hb hz)
  · have := gap_pos (P := P) (s := C.q)
    exact C.shared (h := gap P C.q - 1) (by omega) (by omega) v hb
      ((C.tight v).first hb hz)

/-- A terminal run can end only at the shared place. -/
theorem last_zero (v : V) (he : z ∈ (C.x v).E) (hz : step P.n z ∉ (C.x v).E) :
    z = 0 := by
  by_cases hl : gap P C.q = 1
  · exact (C.x v).common_zero ((C.at_one hl v).last he hz) he
  · have := gap_pos (P := P) (s := C.q)
    obtain ⟨u, hu⟩ := C.onto v
    have hlen : gap P C.q = gap P C.q - 1 + 1 := by omega
    have ht := C.at_succ hlen u
    rw [hu] at ht
    apply C.shared hlen (by omega) u (ht.last he hz)
    rwa [hu]

end Openings

theorem eq_range_of_pred (hp : ∀ i, i + 1 ∈ S → i ∈ S) :
    S = range S.card := by
  have lower (i : ℕ) (hi : i ∈ S) : range (i + 1) ⊆ S := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [range_add_one]
      exact insert_subset hi (ih (hp i hi))
  apply eq_of_subset_of_card_le _ (by rw [card_range])
  intro i hi
  have bound := card_le_card (lower i hi)
  rw [card_range] at bound
  exact mem_range.mpr bound

theorem back_inj {i j : ℕ} (hi : i < n) (hj : j < n)
    (he : back n i = back n j) : i = j := by
  unfold back at he
  split at he <;> split at he <;> omega

theorem back_step {i : ℕ} (hi : i < n) (hne : i ≠ 0) :
    back n (step n i) + 1 = back n i := by
  by_cases h : i + 1 < n
  · rw [step, ite_eq_left h, back, ite_eq_right (Nat.succ_ne_zero i), back, ite_eq_right hne]
    omega
  · rw [step, ite_eq_right h, back, ite_eq_left rfl, back, ite_eq_right hne]
    omega

namespace Openings

variable (C : Openings P V)

/-- The initial interval in coordinates starting at the shared place. -/
theorem B_eq (v : V) : (C.x v).B = range C.D := by
  rw [← C.cardB v]
  apply eq_range_of_pred
  intro i hi
  have hz : i + 1 ∈ shifts P.n (C.x v).B 1 := by
    by_contra hn
    have := C.first_zero v hi hn
    omega
  obtain ⟨j, hj, he⟩ := mem_image.mp hz
  have hji : j = i := by
    unfold step at he
    split at he <;> omega
  obtain rfl := hji
  simpa [shifts] using hj

/-- The terminal interval in reverse coordinates starting at the shared place. -/
theorem E_eq (v : V) : (C.x v).E.image (back P.n) = range C.D := by
  have hc : ((C.x v).E.image (back P.n)).card = C.D := by
    rw [← C.cardE v, card_image_iff]
    exact fun _ hi _ hj => back_inj (mem_range.mp ((C.x v).E_sub hi))
      (mem_range.mp ((C.x v).E_sub hj))
  rw [← hc]
  apply eq_range_of_pred
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_image.mp hi
  have hne : j ≠ 0 := by
    unfold back at he
    split at he <;> omega
  have hz : step P.n j ∈ (C.x v).E := by
    by_contra hn
    exact hne (C.last_zero v hj hn)
  have := back_step (mem_range.mp ((C.x v).E_sub hj)) hne
  exact mem_image.mpr ⟨_, hz, by omega⟩

theorem B_iff (v : V) : z ∈ (C.x v).B ↔ z < C.D := by
  rw [C.B_eq, mem_range]

theorem E_iff (v : V) (hz : z < P.n) : z ∈ (C.x v).E ↔ back P.n z < C.D := by
  rw [← mem_range, ← C.E_eq v, mem_image]
  constructor
  · exact fun he => ⟨_, he, rfl⟩
  · rintro ⟨j, hj, he⟩
    obtain rfl := back_inj (mem_range.mp ((C.x v).E_sub hj)) hz he
    exact hj

theorem a_lt : P.a < C.D := by
  obtain ⟨v, i, hi⟩ := C.incoming
  have h := (C.B_iff v).mp ((C.x v).mem_B.mpr (.inl ⟨_, hi, rfl⟩))
  omega

theorem b_lt : P.b < C.D := by
  obtain ⟨v, i, hi⟩ := C.outgoing
  have he : P.a + i ∈ (C.x v).E := (C.x v).mem_E.mpr (.inl ⟨_, hi, rfl⟩)
  have h := (C.E_iff v (mem_range.mp ((C.x v).E_sub he))).mp he
  have := P.ha
  have := P.size
  have := mem_range.mp ((C.x v).hout hi)
  unfold back at h
  split at h <;> omega

theorem alpha_max (v : V) : (C.x v).α = P.a := by
  have := C.a_lt
  have := P.ha
  have := (C.x v).ha
  have hb := (C.B_iff v).mpr (show P.a - 1 < C.D by omega)
  rcases (C.x v).mem_B.mp hb with ⟨i, _, he⟩ | he <;> omega

theorem beta_max (v : V) : (C.x v).β = P.b := by
  have := C.b_lt
  have := P.hb
  have := P.ha
  have := P.size
  have := (C.x v).hb
  have hn : back P.n (P.b - 1) < P.n := by unfold back; split <;> omega
  have he := (C.E_iff v hn).mpr (by unfold back; split_ifs <;> omega)
  rcases (C.x v).mem_E.mp he with ⟨i, hi, he⟩ | ⟨t, ht, he⟩
  · have := mem_range.mp ((C.x v).hout hi)
    unfold back at he
    split at he <;> omega
  · have := back_inj (n := P.n) (i := t) (j := P.b - 1) (by omega) (by omega) he
    omega

theorem I_eq (v : V) : (C.x v).I = range (C.D - P.a) := by
  ext i
  rw [mem_range]
  constructor
  · intro hi
    have := (C.B_iff v).mp ((C.x v).mem_B.mpr (.inl ⟨_, hi, rfl⟩))
    omega
  · intro hi
    have hb := (C.B_iff v).mpr (show P.a + i < C.D by omega)
    rcases (C.x v).mem_B.mp hb with ⟨j, hj, he⟩ | he
    · exact Nat.add_left_cancel he ▸ hj
    · have := (C.x v).ha
      omega

theorem J_eq (v : V) : (C.x v).J = Ico (P.m - (C.D - P.b)) P.m := by
  have := P.ha
  have := P.hb
  have := P.size
  have := C.b_lt
  ext i
  rw [mem_Ico]
  constructor
  · intro hi
    have he : P.a + i ∈ (C.x v).E := (C.x v).mem_E.mpr (.inl ⟨_, hi, rfl⟩)
    have h := (C.E_iff v (mem_range.mp ((C.x v).E_sub he))).mp he
    have := mem_range.mp ((C.x v).hout hi)
    unfold back at h
    split at h <;> omega
  · rintro ⟨hlo, hi⟩
    have hn : P.a + i < P.n := by omega
    have he := (C.E_iff v hn).mpr (by unfold back; split <;> omega)
    rcases (C.x v).mem_E.mp he with ⟨j, hj, he⟩ | ⟨t, ht, he⟩
    · exact Nat.add_left_cancel he ▸ hj
    · have := (C.x v).hb
      unfold back at he
      split at he <;> omega

end Openings

namespace Openings

variable (C : Openings P V)

/-- The contact pattern of every vertex, with both segments nonempty. -/
theorem contacts (v : V) :
    (C.x v).α = P.a ∧ (C.x v).β = P.b ∧
    (C.x v).I = range (C.D - P.a) ∧ (C.x v).J = Ico (P.m - (C.D - P.b)) P.m ∧
    0 < C.D - P.a ∧ 0 < C.D - P.b :=
  ⟨C.alpha_max v, C.beta_max v, C.I_eq v, C.J_eq v,
    Nat.sub_pos_of_lt C.a_lt, Nat.sub_pos_of_lt C.b_lt⟩

theorem middle_length :
    C.D - P.a + gap P C.q + (C.D - P.b) = P.m := by
  have := C.a_lt
  have := C.b_lt
  have := C.length_eq
  have := P.size
  omega

/-- Longest-path comparison for any splice using an opening. It suffices
to compare paths made by replacing a single non-wrapping interval. -/
def Maximal : Prop := ∀ v, ∀ i ∈ (C.x v).I, ∀ j ∈ (C.x (C.pred v)).J, i < j →
    (i + 1) + C.q + (P.m - j) ≤ P.m

/-- Splicing at the last parent and first child leaves no slack. -/
theorem longest (hmax : C.Maximal) :
    P.n = P.N ∧ P.m - (C.D - P.a) - (C.D - P.b) = C.q := by
  obtain ⟨v, _⟩ := C.incoming
  have := C.a_lt
  have := C.b_lt
  have := C.middle_length
  have := gap_pos (P := P) (s := C.q)
  have hi : C.D - P.a - 1 ∈ (C.x v).I := by
    rw [C.I_eq, mem_range]
    omega
  have hj : P.m - (C.D - P.b) ∈ (C.x (C.pred v)).J := by
    rw [C.J_eq, mem_Ico]
    omega
  have := hmax v _ hi _ hj (by omega)
  have := C.length_eq
  have := C.size
  have := P.test
  omega

end Openings

end Jackson.Circle
