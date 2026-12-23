import Jackson.RootedRemain

/-!
# A source B after deleting y

The only possible external parents in the original graph are r,x,y.
An exit can be followed to y without returning to B, then to x,r.
The three extra positions give the degree allowance for the deletion.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B H : Finset V}
variable {r x y z q v a : V} {D n C : ℕ} {p : List V}

theorem Profile.left_parent (h : Profile G S r x y z D n C) :
    y ∈ fieldSet S r x ∧ G y x := by
  have hy : y ∈ inNeighbors G S x := by rw [h.parentSet]; simp
  exact ⟨h.toBase.field_parent hy, (mem_inNeighbors.mp hy).2⟩

theorem Profile.right_parent (h : Profile G S r x y z D n C) :
    z ∈ fieldSet S r x ∧ G z x := by
  have hz : z ∈ inNeighbors G S x := by rw [h.parentSet]; simp
  exact ⟨h.toBase.field_parent hz, (mem_inNeighbors.mp hz).2⟩

structure Block (G : V → V → Prop) (S B : Finset V) (r x y z : V) (D n C : ℕ) : Prop
    extends Profile G S r x y z D n C where
  nonempty : B.Nonempty
  sub : B ⊆ fieldSet S r x
  noy : y ∉ B
  strongB : Strong G B
  source : ∀ a ∈ fieldSet S r x, ∀ b ∈ B, G a b → a ∈ B ∨ a = y

theorem Profile.block (h : Profile G S r x y z D n C) :
    ∃ B, Block G S B r x y z D n C := by
  have hz : z ∈ (fieldSet S r x).erase y := Finset.mem_erase.mpr
    ⟨h.different.symm, h.right_parent.1⟩
  obtain ⟨B, hb, sub, strong, closed⟩ := exists_source G
    (show ((fieldSet S r x).erase y).Nonempty from ⟨z, hz⟩)
  refine ⟨B, h, hb, sub.trans (Finset.erase_subset _ _),
    fun hm => (Finset.mem_erase.mp (sub hm)).1 rfl, strong, ?_⟩
  intro a ha b hb e
  exact or_iff_not_imp_right.mpr (fun hn => closed a (Finset.mem_erase.mpr ⟨hn, ha⟩) b hb e)

theorem Block.inS (h : Block G S B r x y z D n C) : B ⊆ S :=
  fun _ hb => (mem_field.mp (h.sub hb)).1

theorem Block.noR (h : Block G S B r x y z D n C) : r ∉ B :=
  fun hr => (mem_field.mp (h.sub hr)).2.1 rfl

theorem Block.noX (h : Block G S B r x y z D n C) : x ∉ B :=
  fun hx => (mem_field.mp (h.sub hx)).2.2 rfl

theorem Block.exit_path (h : Block G S B r x y z D n C)
    (hv : v ∈ fieldSet S r x) (hno : v ∉ B) :
    ∃ p, Path G (fieldSet S r x \ B) v y p := by
  obtain ⟨p, hp⟩ := h.field v hv y h.toProfile.left_parent.1
  have off := hp.avoids_region hno h.source
  exact ⟨p, { hp with inside := fun w hw => Finset.mem_sdiff.mpr ⟨hp.inside w hw, off w hw⟩ }⟩

theorem Block.has_exit (h : Block G S B r x y z D n C) :
    ∃ q ∈ B, Sends G S B r x q := by
  obtain ⟨a, ha⟩ := h.nonempty
  have hs : Strong (flip G) (fieldSet S r x) := by
    intro u hu v hv
    obtain ⟨p, hp⟩ := h.field v hv u hu
    exact ⟨_, hp.reverse⟩
  obtain ⟨v, hv, hn, q, hq, e⟩ := enters hs h.toProfile.left_parent.1 h.noy h.sub ha
  exact ⟨q, hq, v, hv, hn, e⟩

theorem Profile.finish (h : Profile G S r x y z D n C)
    (hp : Path G (fieldSet S r x) v a p) (e : G a x) :
    Path G S v r (p ++ [x] ++ [r]) := by
  have sub : fieldSet S r x ⊆ S := fun _ h => (mem_field.mp h).1
  have hno : x ∉ p := fun hm => (mem_field.mp (hp.inside x hm)).2.2 rfl
  apply ((hp.mono sub).snoc h.parent e hno).snoc h.root h.edge
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · exact (mem_field.mp (hp.inside r hm)).2.1 rfl
  exact h.distinct (List.mem_singleton.mp hm).symm

theorem Block.return_path (h : Block G S B r x y z D n C)
    (hp : Path G B v q p) (exit : Sends G S B r x q) :
    ∃ l, Path G S v r l ∧ p.length + 3 ≤ l.length := by
  obtain ⟨w, hw, hno, e⟩ := exit
  obtain ⟨l, hl⟩ := h.exit_path hw hno
  have hd : List.Disjoint p l := fun i hi hm =>
    (Finset.mem_sdiff.mp (hl.inside i hm)).2 (hp.inside i hi)
  have hp' := (hp.mono h.sub).append (hl.mono Finset.sdiff_subset) e hd
  refine ⟨_, h.toProfile.finish hp' h.toProfile.left_parent.2, ?_⟩
  have := hl.positive
  simp only [List.length_append, List.length_singleton]
  omega

theorem Block.degree (h : Block G S B r x y z D n C) (hv : v ∈ B) :
    (inNeighbors G S v).card ≤ (inNeighbors G B v).card +
      (inNeighbors G {y, x} v).card + allowance G r v 1 := by
  let U := inNeighbors G B v ∪ inNeighbors G {y, x} v
  have hu : U.card ≤ (inNeighbors G B v).card + (inNeighbors G {y, x} v).card :=
    Finset.card_union_le _ _
  have sub : ∀ a ∈ inNeighbors G S v, a ∈ U ∨ a = r := by
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    by_cases hr : a = r
    · exact Or.inr hr
    left
    by_cases hx : a = x
    · exact Finset.mem_union_right _ (mem_inNeighbors.mpr ⟨by simp [hx], e⟩)
    rcases h.source a (mem_field.mpr ⟨ha, hr, hx⟩) v hv e with hb | hy
    · exact Finset.mem_union_left _ (mem_inNeighbors.mpr ⟨hb, e⟩)
    exact Finset.mem_union_right _ (mem_inNeighbors.mpr ⟨by simp [hy], e⟩)
  unfold allowance
  split
  · have hs : inNeighbors G S v ⊆ insert r U := fun a ha =>
      Finset.mem_insert.mpr (sub a ha).symm
    exact (Finset.card_le_card hs).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hu 1))
  next hn =>
    have hs : inNeighbors G S v ⊆ U := fun a ha =>
      (sub a ha).resolve_right (fun e => hn (e ▸ (mem_inNeighbors.mp ha).2))
    exact (Finset.card_le_card hs).trans hu

theorem Block.allowed (h : Block G S B r x y z D n C)
    (hq : q ∈ B) (exit : Sends G S B r x q) : Allowed G B r x y q D := by
  refine ⟨hq, h.noy, fun v hv => h.strongB v hv q hq, ?_⟩
  intro v hv p hp
  have hd := h.degree hv
  by_cases e : G r v
  · have hf := (h.toMinimum.children h.error (h.inS hv) e).1
    omega
  obtain ⟨l, hl, hle⟩ := h.return_path hp exit
  have hf := h.floor (mem_field.mp (h.sub hv)).2.1 hl
  simp only [allowance, e, ite_false] at hd ⊢
  omega

theorem Profile.no_y_route (h : Profile G S r x y z D n C)
    (sub : H ⊆ fieldSet S r x) (allow : Allowed G H r x y q D)
    (hp : Path G (fieldSet S r x) a y p) (e : G r a) (len : 3 ≤ p.length)
    (off : ∀ b ∈ p, b ∉ H) : False := by
  obtain ⟨J, ⟨b, hb⟩, hj, hs, closed⟩ :=
    exists_source G (show H.Nonempty from ⟨q, allow.target⟩)
  obtain ⟨l, hl⟩ := allow.reach b (hj hb)
  obtain ⟨w, hw, dep⟩ := hl.lastDeparture hb hj
  have hf : ∀ v ∈ J, ∀ l, Path G J v w l →
      min (D - allowance G r v 1) (l.length + 3) ≤
        (inNeighbors G J v).card + (inNeighbors G {y, x} v).card := by
    intro v hv l hpath
    obtain ⟨m, hm, hlen⟩ := dep hpath
    have hdeg := allow.floor v (hj hv) m hm
    have hsub : inNeighbors G H v ⊆ inNeighbors G J v := by
      intro a ha
      obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
      exact mem_inNeighbors.mpr ⟨closed a ha v hv e, e⟩
    have := Finset.card_le_card hsub
    omega
  have h2 : 2 ≤ (inNeighbors G J w).card := by
    have hdeg := hf w hw _ (Path.singleton hw)
    rw [List.length_singleton] at hdeg
    have := allowance_le G r w 1
    have := h.toCounter.large h.error
    have := pair_bound G y x w
    omega
  have hsub : fieldSet S r x ⊆ S := fun _ h => (mem_field.mp h).1
  have hnr : r ∉ p := fun hm => (mem_field.mp (hp.inside r hm)).2.1 rfl
  have hy := (hp.mono hsub).cons h.root e hnr
  have hmiss : ∀ b ∈ r :: p, b ∉ J := by
    intro a ha h
    rcases List.mem_cons.mp ha with he | hm
    · exact (mem_field.mp (sub (hj h))).2.1 he
    exact off a hm (hj h)
  have hnx : x ∉ r :: p := fun hm => (List.mem_cons.mp hm).elim h.distinct
    (fun h => (mem_field.mp (hp.inside x h)).2.2 rfl)
  have hyx := hy.snoc h.parent h.left_parent.2 hnx
  have payy : Paid G S J r y 1 :=
    ⟨_, hy, hmiss, by rw [List.length_cons]; omega⟩
  have payx : Paid G S J r x 2 := by
    refine ⟨_, hyx, ?_, ?_⟩
    · intro a ha h
      rcases List.mem_append.mp ha with hm | hm
      · exact hmiss a hm h
      exact (mem_field.mp (sub (hj h))).2.2 (List.mem_singleton.mp hm)
    rw [List.length_append, List.length_cons, List.length_singleton]
    omega
  refine h.last_sender (hj.trans sub) hs hw (δ := 1) le_rfl (A := [y, x]) (by simp) ?_ h2 ?_
  · intro l a t he
    cases l with
    | nil => exact (List.cons.inj he).1 ▸ payy
    | cons b l =>
      have he' := (List.cons.inj he).2
      cases l with
      | nil => exact (List.cons.inj he').1 ▸ payx
      | cons => simp at he'
  simpa using hf

end Jackson.Rooted
