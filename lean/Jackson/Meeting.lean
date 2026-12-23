import Jackson.Entrance
import Jackson.Traversal

/-!
# The last meeting with an entrance

A path from the grouped set to a long exterior cycle must hit an entrance.
From its last such meeting there are two useful routes. The route to the
cycle limits outside parents of a smaller source. Following the entrance
instead gives a departure to its last vertex for testing the new target.
-/

namespace Jackson

variable {V ι : Type*} {G : V → V → Prop} {S J K : Finset V}
variable {y h g x u z v : V} {B Q C p q : List V} {group : V → ι} {f L : ℕ}

/-- In the original direction one start in a group can have an exceptional
destination. If different from the start, it is reached by a single arc. -/
def Crossings (G : V → V → Prop) (K : Finset V) (group : V → ι) (f : ℕ) : Prop :=
  ∀ h ∈ K, ∃ w ∈ K, group w = group h ∧ (w = h ∨ G h w) ∧
    ∀ x ∈ K, x ≠ h → x ≠ w → ∃ p, Path G K h x p ∧ f ≤ p.length

/-- The smaller region and the last departure used in testing a prefix.
The only possible extra parent beyond the entrance is the vertex w. -/
def Meeting (G : V → V → Prop) (S J K : Finset V) (group : V → ι)
    (h g : V) (B : List V) : Prop :=
  ∃ (T : Finset V) (u w : V), T.Nonempty ∧ T ⊆ J ∧ Strong G T ∧ u ∈ T ∧ w ∈ K ∧
    group w = group h ∧ (w = h ∨ G h w) ∧
    (∀ x ∈ T, x ∉ K ∧ x ∉ B) ∧
    (∀ x ∈ S, ∀ z ∈ T, G x z → x ∈ T ∨ x ∈ B ∨ x = w) ∧
    ∃ q, Entrance G J K u g (u :: q) ∧ (∀ v ∈ q, v ∉ T) ∧ (∀ v ∈ q, v ∉ B)

/-- Reachability composes even when the two given paths overlap. -/
theorem Path.reach_append (hp : Path G S u x p) (hq : Path G S x v q) :
    ∃ r, Path G S u v r := by
  have hr := hq.propagate (fun w => ∃ r, Path G S u w r) ⟨p, hp⟩
    (fun _ _ _ hw e _ h => by
      obtain ⟨_, hr⟩ := h
      exact hr.reach_snoc hw e)
  exact hr v hq.end_mem

variable [DecidableEq V]

private def outside (J K : Finset V) (B : List V) : Finset V :=
  J.filter (fun v => v ∉ K ∧ v ∉ B)

private theorem mem_outside : v ∈ outside J K B ↔ v ∈ J ∧ v ∉ K ∧ v ∉ B :=
  Finset.mem_filter

/-- Crossing the grouped set to a parent of an exterior path would let
us traverse a long exterior cycle while keeping the entrance simple. -/
private theorem crossing_contradiction
    (hsub : K ⊆ J) (hb : Entrance G (insert y J) K y h B)
    (cap : ∀ x p, Path G (insert y J) y x p → p.length ≤ f + L)
    (hc : Cycle G (outside J K B) C) (hlarge : L < C.length)
    (hp : Path G K h x p) (hlen : f ≤ p.length)
    (e : G x u) (hq : Path G (outside J K B) u v q) (hv : v ∈ C) : False := by
  obtain ⟨a, l, hl, hle⟩ := hq.through_cycle hc hv
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  have hK : K ⊆ insert y J := fun _ h => Finset.mem_insert_of_mem (hsub h)
  have hR : outside J K B ⊆ insert y J :=
    fun _ h => Finset.mem_insert_of_mem (mem_outside.mp h).1
  have hd : List.Disjoint B r := by
    intro w hw hr
    have he := hb.only w hw (hp.inside w (.tail _ hr))
    exact hp.nodup.notMem (he ▸ hr)
  have hi := hb.toPath.continueTo (hp.mono hK) hd
  have hdl : List.Disjoint (B ++ r) l := by
    intro w hw hm
    obtain ⟨_, hk, hb'⟩ := mem_outside.mp (hl.inside w hm)
    exact (List.mem_append.mp hw).elim hb' (fun hr => hk (hp.inside w (.tail _ hr)))
  have hcap := cap a _ (hi.append (hl.mono hR) e hdl)
  have hpos := hb.toPath.positive
  simp only [List.length_append, List.length_cons] at hcap hlen
  omega

/-- The route to the other entrance end stays outside the first entrance,
and its only vertex in the grouped set is that end. -/
private theorem depart_to_group {T : Finset V}
    (hy : y ∉ J) (hsub : K ⊆ J)
    (hq : Entrance G (insert y J) K y g Q)
    (meet : ∀ a ∈ B, a ∈ Q → a = y)
    (ht : T.Nonempty)
    (reach : ∀ a ∈ T, ∃ l, Path G (outside J K B) a z l)
    (hz : z ∈ Q) :
    ∃ u ∈ T, ∃ q, Entrance G J K u g (u :: q) ∧ (∀ v ∈ q, v ∉ T) ∧ (∀ v ∈ q, v ∉ B) := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨l, hl⟩ := reach a ha
  have hzy : z ≠ y := fun e => hy (e ▸ (mem_outside.mp hl.end_in).1)
  obtain ⟨l₁, rfl⟩ := List.head?_eq_some_iff.mp hq.first
  obtain ⟨s, r, rfl⟩ := List.append_of_mem ((List.mem_cons.mp hz).resolve_left hzy)
  have hs := Path.suffix (p := y :: s) hq.toPath
  let R := insert g (outside J K B)
  have hsr : Path G R z g (z :: r) := by
    refine { hs with inside := ?_ }
    intro w hw
    have hw' : w ∈ s ++ z :: r := List.mem_append_right _ hw
    have hwq : w ∈ y :: (s ++ z :: r) := .tail _ hw'
    have hne : w ≠ y := fun e => hq.nodup.notMem (e ▸ hw')
    by_cases hk : w ∈ K
    · exact Finset.mem_insert.mpr (.inl (hq.only w hwq hk))
    exact Finset.mem_insert_of_mem (mem_outside.mpr
      ⟨(Finset.mem_insert.mp (hs.inside w hw)).resolve_left hne, hk,
        fun h => hne (meet w h hwq)⟩)
  have hrsub : outside J K B ⊆ R := fun _ h => Finset.mem_insert_of_mem h
  obtain ⟨p, hp⟩ := (hl.mono hrsub).reach_append hsr
  obtain ⟨u, hu, q, huq, hmiss⟩ := hp.depart ha
  have hr : ∀ w ∈ R, w ∈ J ∧ w ∉ B ∧ (w ∈ K → w = g) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hm
    · exact ⟨hsub hq.target, fun h => hy (meet _ h hq.end_mem ▸ hsub hq.target), fun _ => rfl⟩
    obtain ⟨hj, hk, hb⟩ := mem_outside.mp hm
    exact ⟨hj, hb, fun h => False.elim (hk h)⟩
  exact ⟨u, hu, q, ⟨huq.mono (fun w h => (hr w h).1), hq.target,
    fun w h => (hr w (huq.inside w h)).2.2⟩, hmiss,
    fun w h => (hr w (huq.inside w (.tail _ h))).2.1⟩

/-- Take a strong source of the ancestors of the meeting. The two
continuations need only be reachable separately. -/
private theorem meeting_of_suffix
    (hy : y ∉ J) (hsub : K ⊆ J)
    (only : ∀ a ∈ S, ∀ b ∈ J, G a b → a ∈ J ∨ a = y)
    (hb : Entrance G (insert y J) K y h B)
    (hq : Entrance G (insert y J) K y g Q)
    (meet : ∀ a ∈ B, a ∈ Q → a = y)
    (cross : Crossings G K group f)
    (cap : ∀ x p, Path G (insert y J) y x p → p.length ≤ f + L)
    (hc : Cycle G (outside J K B) C) (hlarge : L < C.length)
    (hz : z ∈ Q) (hp : Path G (outside J K B) z v p) (hv : v ∈ C) :
    Meeting G S J K group h g B := by
  obtain ⟨T, ht, htR, hst, hclosed, reach⟩ := exists_source_to G hp.start_in
  have htJ : T ⊆ J := fun _ h => (mem_outside.mp (htR h)).1
  obtain ⟨u, hu, dep⟩ := depart_to_group hy hsub hq meet ht reach hz
  obtain ⟨w, hw, hwg, hwe, paths⟩ := cross h hb.target
  refine ⟨T, u, w, ht, htJ, hst, hu, hw, hwg, hwe,
    fun _ h => (mem_outside.mp (htR h)).2, ?_, dep⟩
  intro a ha b hb' e
  by_cases hab : a ∈ B
  · exact Or.inr (Or.inl hab)
  have haj := (only a ha b (htJ hb') e).resolve_right (fun h => hab (h.symm ▸ hb.start_mem))
  by_cases hak : a ∈ K
  · by_cases haw : a = w
    · exact Or.inr (Or.inr haw)
    have hah : a ≠ h := fun h' => hab (h'.symm ▸ hb.end_mem)
    obtain ⟨k, hk, hlen⟩ := paths a hak hah haw
    obtain ⟨l, hl⟩ := reach b hb'
    obtain ⟨r, hr⟩ := hl.reach_append hp
    exact False.elim (crossing_contradiction hsub hb cap hc hlarge hk hlen e hr hv)
  exact Or.inl (hclosed a (mem_outside.mpr ⟨haj, hak, hab⟩) b hb' e)

/-- An exit from the grouped set towards the exterior cycle must meet
any entrance ending in a different group from the exit vertex. -/
private theorem must_hit
    (hsub : K ⊆ J) (hb : Entrance G (insert y J) K y h B)
    (cross : Crossings G K group f)
    (cap : ∀ x p, Path G (insert y J) y x p → p.length ≤ f + L)
    (hc : Cycle G (outside J K B) C) (hlarge : L < C.length)
    (hx : x ∈ K) (hne : group x ≠ group h)
    (e : G x u) (hp : Path G J u v p) (hk : ∀ a ∈ p, a ∉ K) (hv : v ∈ C) :
    ∃ a ∈ p, a ∈ B := by
  obtain ⟨w, _, hwg, _, paths⟩ := cross h hb.target
  have hxh : x ≠ h := fun he => hne (congrArg group he)
  have hxw : x ≠ w := fun he => hne ((congrArg group he).trans hwg)
  obtain ⟨l, hl, hlen⟩ := paths x hx hxh hxw
  by_contra hn
  have hpo : Path G (outside J K B) u v p :=
    { hp with inside := fun a ha =>
        mem_outside.mpr ⟨hp.inside a ha, hk a ha, fun h => hn ⟨a, ha, h⟩⟩ }
  exact crossing_contradiction hsub hb cap hc hlarge hl hlen e hpo hv

/-- First half of Lemma de:exterior. After possibly exchanging the
entrances, a long exterior cycle produces a smaller strong region,
its outside-parent bound and a last departure to the second group. -/
theorem exists_meeting
    (hy : y ∉ J) (hsub : K ⊆ J) (hstrong : Strong G J)
    (only : ∀ a ∈ S, ∀ b ∈ J, G a b → a ∈ J ∨ a = y)
    (hb : Entrance G (insert y J) K y h B)
    (hq : Entrance G (insert y J) K y g Q)
    (hne : group h ≠ group g) (meet : ∀ a ∈ B, a ∈ Q → a = y)
    (cross : Crossings G K group f)
    (cap : ∀ x p, Path G (insert y J) y x p → p.length ≤ f + L)
    (hc : Cycle G J C) (hlarge : L < C.length)
    (miss : ∀ v ∈ C, v ∉ K ∧ v ∉ B ∧ v ∉ Q) :
    Meeting G S J K group h g B ∨ Meeting G S J K group g h Q := by
  have hcycle := hc
  obtain ⟨v, _, hpath, _⟩ := hc
  have hcb : Cycle G (outside J K B) C := hcycle.restrict (fun a ha =>
    mem_outside.mpr ⟨hpath.inside a ha, (miss a ha).1, (miss a ha).2.1⟩)
  have hcq : Cycle G (outside J K Q) C := hcycle.restrict (fun a ha =>
    mem_outside.mpr ⟨hpath.inside a ha, (miss a ha).1, (miss a ha).2.2⟩)
  have hv := hpath.start_mem
  obtain ⟨p, hp⟩ := hstrong h (hsub hb.target) v hpath.start_in
  obtain ⟨x, hx, l, hl, hk⟩ := hp.depart hb.target
  cases l with
  | nil =>
    have he : x = v := Option.some.inj hl.last
    exact False.elim ((miss v hv).1 (he ▸ hx))
  | cons u r =>
    have e := (List.isChain_cons_cons.mp hl.chain).1
    have hu : Path G J u v (u :: r) := Path.suffix (p := [x]) hl
    have hit : ∃ a ∈ u :: r, a ∈ B ∨ a ∈ Q := by
      by_cases hgx : group x = group g
      · have hxh : group x ≠ group h := fun he => hne (he.symm.trans hgx)
        obtain ⟨a, ha, hab⟩ := must_hit hsub hb cross cap hcb hlarge hx hxh e hu hk hv
        exact ⟨a, ha, Or.inl hab⟩
      · obtain ⟨a, ha, haq⟩ := must_hit hsub hq cross cap hcq hlarge hx hgx e hu hk hv
        exact ⟨a, ha, Or.inr haq⟩
    obtain ⟨s, z, t, hs, hz, ht⟩ := last_contact (fun a => a ∈ B ∨ a ∈ Q) hit
    rw [hs] at hu hk
    have hzv := hu.suffix
    have hzy : z ≠ y := fun he => hy (he ▸ hzv.start_in)
    have htk : ∀ a ∈ z :: t, a ∉ K := fun a ha => hk a (List.mem_append_right _ ha)
    rcases hz with hzb | hzq
    · have hzo : Path G (outside J K Q) z v (z :: t) := by
        refine { hzv with inside := ?_ }
        intro a ha
        refine mem_outside.mpr ⟨hzv.inside a ha, htk a ha, ?_⟩
        rcases List.mem_cons.mp ha with rfl | hm
        · exact fun h => hzy (meet _ hzb h)
        exact fun h => ht a hm (.inr h)
      exact Or.inr (meeting_of_suffix hy hsub only hq hb (fun a h h' => meet a h' h)
        cross cap hcq hlarge hzb hzo hv)
    · have hzo : Path G (outside J K B) z v (z :: t) := by
        refine { hzv with inside := ?_ }
        intro a ha
        refine mem_outside.mpr ⟨hzv.inside a ha, htk a ha, ?_⟩
        rcases List.mem_cons.mp ha with rfl | hm
        · exact fun h => hzy (meet _ h hzq)
        exact fun h => ht a hm (.inl h)
      exact Or.inl (meeting_of_suffix hy hsub only hb hq meet cross cap hcb hlarge hzq hzo hv)

end Jackson
