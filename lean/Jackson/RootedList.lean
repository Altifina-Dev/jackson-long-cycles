import Jackson.RootedProfile

/-!
# Restoring the last sender (§5.3)

Each listed vertex needs a sufficiently long approach avoiding J. These
approaches need not be the same path. Only the last listed vertex sending
to J is used. If none sends, the first contact from the root, together
with all direct children, gives a nonempty set for restoration.
-/

namespace Jackson.Rooted

variable {V : Type*} {G : V → V → Prop} {S J : Finset V}
variable {r x y z v w a : V} {n C D δ i : ℕ} {A p : List V}

open scoped Classical in
noncomputable def allowance (G : V → V → Prop) (r v : V) (δ : ℕ) :=
  if G r v then δ else 0

theorem allowance_le (G : V → V → Prop) (r v : V) (δ : ℕ) : allowance G r v δ ≤ δ := by
  unfold allowance
  split <;> omega

def Paid (G : V → V → Prop) (S J : Finset V) (r a : V) (i : ℕ) : Prop :=
  ∃ p, Path G S r a p ∧ (∀ b ∈ p, b ∉ J) ∧ 2 * i + 1 ≤ p.length

theorem Paid.use (h : Paid G S J r a i) (e : G a v) : Approach G S J r v i := by
  obtain ⟨p, hp, miss, len⟩ := h
  exact ⟨a, p, hp, miss, len, e⟩

theorem first_approach (hs : Strong G S) (hr : r ∈ S) (hn : r ∉ J)
    (sub : J ⊆ S) (hw : w ∈ J) : ∃ v ∈ J, Approach G S J r v 0 := by
  obtain ⟨p, hp⟩ := hs r hr w (sub hw)
  obtain ⟨v, l, hl⟩ := hp.enter hw
  obtain ⟨a, q, rfl, hq, e, hno⟩ := hl.toPath.unsnoc (fun he => hn (he.symm ▸ hl.target))
  refine ⟨v, hl.target, a, q, hq, ?_, hq.positive, e⟩
  intro b hb hj
  exact hno (hl.only b (List.mem_append_left _ hb) hj ▸ hb)

variable [DecidableEq V]

theorem no_late_parent {l t : List V} (hv : v ∈ J)
    (late : ∀ b ∈ t, ¬ ∃ v ∈ J, G b v) :
    (inNeighbors G (l ++ a :: t).toFinset v).card ≤
      l.length + if v ∈ outNeighbors G J a then 1 else 0 := by
  have inc : ∀ b ∈ inNeighbors G (l ++ a :: t).toFinset v,
      b ∈ l.toFinset ∨ b = a ∧ v ∈ outNeighbors G J a := by
    intro b hb
    obtain ⟨hb, e⟩ := mem_inNeighbors.mp hb
    rcases List.mem_append.mp (List.mem_toFinset.mp hb) with hl | ht
    · exact .inl (List.mem_toFinset.mpr hl)
    rcases List.mem_cons.mp ht with he | hm
    · exact .inr ⟨he, mem_outNeighbors.mpr ⟨hv, he ▸ e⟩⟩
    exact False.elim (late b hm ⟨v, hv, e⟩)
  split
  · have sub : inNeighbors G (l ++ a :: t).toFinset v ⊆ insert a l.toFinset := by
      intro b hb
      exact Finset.mem_insert.mpr ((inc b hb).imp_right And.left).symm
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (List.toFinset_card_le _) 1))
  next hn =>
    have sub : inNeighbors G (l ++ a :: t).toFinset v ⊆ l.toFinset := by
      intro b hb
      exact (inc b hb).resolve_right (fun h => hn h.2)
    exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem Profile.last_sender (h : Profile G S r x y z D n C)
    (sub : J ⊆ fieldSet S r x) (hs : Strong G J) (hw : w ∈ J)
    (hδ : δ ≤ 1) (len : A.length ≤ 3)
    (paid : ∀ l a t, A = l ++ a :: t → Paid G S J r a (δ + l.length))
    (parent : 2 ≤ (inNeighbors G J w).card)
    (floor : ∀ v ∈ J, ∀ p, Path G J v w p →
      min (D - allowance G r v δ) (p.length + 3) ≤
        (inNeighbors G J v).card + (inNeighbors G A.toFinset v).card) : False := by
  have sub' : J ⊆ S := fun _ h => (mem_field.mp (sub h)).1
  have hr : r ∉ J := fun h => (mem_field.mp (sub h)).2.1 rfl
  have hx : x ∉ J := fun h => (mem_field.mp (sub h)).2.2 rfl
  have hlarge := h.toCounter.large h.error
  by_cases hit : ∃ a ∈ A, ∃ v ∈ J, G a v
  · obtain ⟨l, a, t, rfl, ⟨v, hv, e⟩, late⟩ := last_contact (fun a => ∃ v ∈ J, G a v) hit
    rw [List.length_append, List.length_cons] at len
    have ht : (outNeighbors G J a).Nonempty := ⟨v, mem_outNeighbors.mpr ⟨hv, e⟩⟩
    refine h.toMinimum.restore_parent (j := δ + l.length) (by omega) sub' hr hx hs hw ht
      (fun _ hm => (mem_outNeighbors.mp hm).1)
      (fun b hb => (paid l a t rfl).use (mem_outNeighbors.mp hb).2) parent ?_
    intro b p _ hp
    have hb := hp.start_in
    have hdeg := floor b hb p hp
    have hcnt := no_late_parent (l := l) (a := a) hb late
    have hallow := allowance_le G r b δ
    omega
  obtain ⟨v, hv, path⟩ := first_approach h.strong h.root hr sub' hw
  let T := insert v (outNeighbors G J r)
  have ht : T.Nonempty := ⟨v, Finset.mem_insert_self _ _⟩
  have htj : T ⊆ J := Finset.insert_subset_iff.mpr ⟨hv, fun _ hm => (mem_outNeighbors.mp hm).1⟩
  refine h.toMinimum.restore_parent (j := 0) h.lower sub' hr hx hs hw ht htj ?_ parent ?_
  · intro b hb
    rcases Finset.mem_insert.mp hb with he | hm
    · exact he.symm ▸ path
    exact ⟨r, _, Path.singleton h.root, by simpa using hr, le_rfl, (mem_outNeighbors.mp hm).2⟩
  intro b p _ hp
  have hb := hp.start_in
  have hdeg := floor b hb p hp
  have hem : inNeighbors G A.toFinset b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    exact hit ⟨a, List.mem_toFinset.mp ha, b, hb, e⟩
  rw [hem, Finset.card_empty] at hdeg
  by_cases e : G r b
  · have hbt : b ∈ T := Finset.mem_insert_of_mem (mem_outNeighbors.mpr ⟨hb, e⟩)
    rw [ite_eq_left hbt]
    have := allowance_le G r b δ
    omega
  simp only [allowance, e, ite_false] at hdeg
  omega

end Jackson.Rooted
