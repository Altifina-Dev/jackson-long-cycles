import Jackson.RootedList

/-!
# Greedy deletion to an exit

The deleted path stops just before q. The first loss estimate charges
each lost parent to the maximum path order from t. The second estimate
uses the maximum path order from the affected vertex itself and loses
one unit in total. Induction at the first deleted vertex proves both
estimates without separately indexing the first and last losses.
-/

namespace Jackson.Rooted

variable {V : Type*} {G : V → V → Prop} {S H : Finset V}
variable {q t v w : V} {P R : List V}

theorem longest_path (P : List V → Prop) (n : ℕ)
    (hne : ∃ p, P p) (bounded : ∀ p, P p → p.length ≤ n) :
    ∃ p, P p ∧ ∀ l, P l → l.length ≤ p.length := by
  classical
  obtain ⟨l, hl⟩ := hne
  have hex : ∃ i : ℕ, ∃ p, P p ∧ n - p.length = i := ⟨_, l, hl, rfl⟩
  obtain ⟨p, hp, he⟩ := Nat.find_spec hex
  refine ⟨p, hp, fun q hq => ?_⟩
  have := Nat.find_min' hex ⟨q, hq, rfl⟩
  have := bounded q hq
  omega

noncomputable def orderTo (G : V → V → Prop) (H : Finset V) (t q : V) : ℕ := by
  classical
  exact if h : ∃ p, Path G H t q p then
    (longest_path (Path G H t q) H.card h (fun _ hp => hp.card_bound)).choose.length
  else 0

theorem order_spec (hne : ∃ p, Path G H t q p) :
    ∃ p, Path G H t q p ∧ p.length = orderTo G H t q ∧
      ∀ l, Path G H t q l → l.length ≤ p.length := by
  unfold orderTo
  rw [dite_eq_left hne]
  let e := longest_path (Path G H t q) H.card hne (fun _ hp => hp.card_bound)
  exact ⟨e.choose, e.choose_spec.1, rfl, e.choose_spec.2⟩

theorem order_bound (hp : Path G H t q P) : P.length ≤ orderTo G H t q := by
  obtain ⟨_, _, he, hl⟩ := order_spec ⟨P, hp⟩
  exact (hl _ hp).trans_eq he

theorem order_mono (sub : H ⊆ S) (hne : ∃ p, Path G H t q p) :
    orderTo G H t q ≤ orderTo G S t q := by
  obtain ⟨_, hp, he, _⟩ := order_spec hne
  exact he.symm.trans_le (order_bound (hp.mono sub))

variable [DecidableEq V]

structure Greedy (G : V → V → Prop) (H : Finset V) (t q : V) (P : List V) : Prop where
  path : Path G H t q (P ++ [q])
  last : (inNeighbors G P.toFinset q).card ≤ 1
  loss : ∀ v ∈ H \ P.toFinset, ∀ R, Path G (H \ P.toFinset) v q R →
    0 < (inNeighbors G P.toFinset v).card →
      R.length + (inNeighbors G P.toFinset v).card ≤ orderTo G H t q ∧
      R.length + (inNeighbors G P.toFinset v).card ≤ orderTo G H v q + 1

theorem insert_loss (G : V → V → Prop) (H : Finset V) (t v : V) :
    (inNeighbors G (insert t H) v).card ≤ (inNeighbors G H v).card + 1 := by
  have sub : inNeighbors G (insert t H) v ⊆ insert t (inNeighbors G H v) := by
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    rcases Finset.mem_insert.mp ha with he | hm
    · exact Finset.mem_insert.mpr (.inl he)
    exact Finset.mem_insert_of_mem (mem_inNeighbors.mpr ⟨hm, e⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem insert_miss (h : ¬ G t v) : inNeighbors G (insert t H) v = inNeighbors G H v := by
  ext a
  simp only [mem_inNeighbors, Finset.mem_insert]
  constructor
  · exact fun hz => ⟨hz.1.resolve_left (fun he => h (he ▸ hz.2)), hz.2⟩
  exact fun hz => ⟨Or.inr hz.1, hz.2⟩

theorem step_bound (ht : t ∈ H) (e : G t w) (hne : ∃ p, Path G (H.erase t) w q p) :
    orderTo G (H.erase t) w q + 1 ≤ orderTo G H t q := by
  obtain ⟨l, hp, he, _⟩ := order_spec hne
  have hno : t ∉ l := fun hm => (Finset.mem_erase.mp (hp.inside t hm)).1 rfl
  rw [← he]
  exact order_bound ((hp.mono (Finset.erase_subset _ _)).cons ht e hno)

theorem Greedy.cons (g : Greedy G (H.erase t) w q P)
    (ht : t ∈ H) (e : G t w) (miss : ¬ G t q)
    (best : ∀ v, G t v → (∃ p, Path G (H.erase t) v q p) →
      orderTo G (H.erase t) w q ≤ orderTo G (H.erase t) v q) :
    Greedy G H t q (t :: P) := by
  have hno : t ∉ P ++ [q] := fun hm =>
    (Finset.mem_erase.mp (g.path.inside t hm)).1 rfl
  refine ⟨(g.path.mono (Finset.erase_subset _ _)).cons ht e hno, ?_, ?_⟩
  · rw [List.toFinset_cons, insert_miss miss]
    exact g.last
  have he : H \ (t :: P).toFinset = H.erase t \ P.toFinset := by
    ext a
    simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, Finset.mem_erase, not_or]
    exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩
  rw [he, List.toFinset_cons]
  intro v hv R hR loss
  have hne : ∃ p, Path G (H.erase t) v q p := ⟨_, hR.mono Finset.sdiff_subset⟩
  have hmono := order_mono (Finset.erase_subset t H) hne
  have hlen := order_bound (hR.mono (show H.erase t \ P.toFinset ⊆ H.erase t
    from Finset.sdiff_subset))
  have hcost := insert_loss G P.toFinset t v
  have hs := step_bound ht e ⟨_, g.path⟩
  by_cases hpos : 0 < (inNeighbors G P.toFinset v).card
  · obtain ⟨h1, h2⟩ := g.loss v hv R hR hpos
    by_cases etv : G t v
    · have hmin := best v etv hne
      omega
    rw [insert_miss etv]
    omega
  have etv : G t v := by
    by_contra hn
    rw [insert_miss hn] at loss
    exact hpos loss
  have hbound := step_bound ht etv hne
  omega

theorem exists_greedy (hne : ∃ p, Path G H t q p) : ∃ P, Greedy G H t q P := by
  classical
  induction hsize : H.card using Nat.strong_induction_on generalizing H t with
  | h n ih =>
  obtain ⟨p, hp⟩ := hne
  by_cases he : t = q
  · subst t
    refine ⟨[], Path.singleton hp.start_in, ?_, ?_⟩
    · simp [inNeighbors, outNeighbors]
    simp [inNeighbors, outNeighbors]
  by_cases e : G t q
  · have hne : q ∉ [t] := by simp [Ne.symm he]
    have path := (Path.singleton hp.start_in).snoc hp.end_in e hne
    have bound : ∀ v, (inNeighbors G [t].toFinset v).card ≤ 1 := by
      intro v
      have sub : inNeighbors G [t].toFinset v ⊆ [t].toFinset :=
        fun _ h => (mem_inNeighbors.mp h).1
      simpa using Finset.card_le_card sub
    refine ⟨[t], path, bound q, ?_⟩
    intro v hv R hR hpos
    have ev : G t v := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
      have hat : a = t := by simpa using ha
      exact hat ▸ e
    have hno : t ∉ R := fun hm => (Finset.mem_sdiff.mp (hR.inside t hm)).2 (by simp)
    have hR' := hR.mono (show H \ [t].toFinset ⊆ H from Finset.sdiff_subset)
    have h1 := order_bound (hR'.cons hp.start_in ev hno)
    have h2 := order_bound hR'
    have := bound v
    rw [List.length_cons] at h1
    omega
  let U := (H.erase t).filter (fun w => G t w ∧ ∃ p, Path G (H.erase t) w q p)
  have hu : U.Nonempty := by
    obtain ⟨v, l, _, hl, etv, hno⟩ := hp.uncons he
    have hl' : Path G (H.erase t) v q l :=
      { hl with inside := fun w hw =>
          Finset.mem_erase.mpr ⟨fun e => hno (e ▸ hw), hl.inside w hw⟩ }
    exact ⟨v, Finset.mem_filter.mpr ⟨hl'.start_in, etv, l, hl'⟩⟩
  obtain ⟨w, hw, hmin⟩ := U.exists_min_image (fun w => orderTo G (H.erase t) w q) hu
  obtain ⟨_, etw, hwq⟩ := Finset.mem_filter.mp hw
  have hlt : (H.erase t).card < n := hsize ▸ Finset.card_erase_lt_of_mem hp.start_in
  obtain ⟨P, g⟩ := ih _ hlt hwq rfl
  refine ⟨_, g.cons hp.start_in etw e ?_⟩
  rintro v etv ⟨l, hl⟩
  exact hmin v (Finset.mem_filter.mpr ⟨hl.start_in, etv, l, hl⟩)

end Jackson.Rooted
