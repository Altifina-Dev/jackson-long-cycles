import Jackson.Access
import Jackson.Departure

/-!
# Two entrances in different groups

We prove the two-path case of the separation argument directly. Follow one
entrance up to its last meeting with the other, producing a common initial
path and two disjoint branches. If the branches separate after the root,
use an entrance avoiding their fork to move the fork closer to the root.
The only other obstruction is that all first contacts are in one group.
In that case discarding this group will suffice.
-/

namespace Jackson

variable {V ι : Type*} {G : V → V → Prop} {S J K : Finset V}
variable {a b c y z : V} {p q r t l : List V} {group : V → ι}

/-- Split at the first occurrence of a vertex satisfying a predicate. -/
theorem first_contact (P : V → Prop) (h : ∃ v ∈ l, P v) :
    ∃ (s : List V) (w : V) (r : List V), l = s ++ w :: r ∧ P w ∧ ∀ v ∈ s, ¬ P v := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    obtain ⟨v, hv, hp⟩ := h
    have hvt : v ∈ t := (List.mem_cons.mp hv).resolve_left (fun e => ha (e ▸ hp))
    obtain ⟨s, w, r, rfl, hw, hs⟩ := ih ⟨v, hvt, hp⟩
    refine ⟨a :: s, w, r, rfl, hw, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ha
    exact hs x hm

/-- The analogous split at the last contact, keeping the exact suffix. -/
theorem last_contact (P : V → Prop) (h : ∃ v ∈ l, P v) :
    ∃ (s : List V) (w : V) (r : List V), l = s ++ w :: r ∧ P w ∧ ∀ v ∈ r, ¬ P v := by
  have hr : ∃ v ∈ l.reverse, P v := by
    obtain ⟨v, hv, hp⟩ := h
    exact ⟨v, List.mem_reverse.mpr hv, hp⟩
  obtain ⟨s, w, r, he, hw, hs⟩ := first_contact P hr
  refine ⟨r.reverse, w, s.reverse, ?_, hw, fun v hv => hs v (List.mem_reverse.mp hv)⟩
  simpa using congrArg List.reverse he

theorem Path.through (hp : Path G S y a (t ++ z :: p)) :
    Path G S y z (t ++ [z]) := by
  have hn := hp.nodup
  rw [show t ++ z :: p = (t ++ [z]) ++ p by simp] at hn
  refine ⟨(List.nodup_append'.mp hn).1, (List.isChain_split.mp hp.chain).1,
    ?_, ?_, by simp⟩
  · intro v hv
    apply hp.inside
    rw [show t ++ z :: p = (t ++ [z]) ++ p by simp]
    exact List.mem_append_left _ hv
  · simpa using hp.first

/-- The path meets the designated set precisely at its final vertex. -/
structure Entrance (G : V → V → Prop) (S K : Finset V) (y a : V) (p : List V) : Prop
    extends Path G S y a p where
  target : a ∈ K
  only : ∀ v ∈ p, v ∈ K → v = a

/-- Truncate a path at its first contact with a set containing its end. -/
theorem Path.enter (hp : Path G S y a p) (ha : a ∈ K) :
    ∃ b q, Entrance G S K y b q := by
  obtain ⟨t, b, q, rfl, hb, ht⟩ :=
    first_contact (fun v => v ∈ K) ⟨a, hp.end_mem, ha⟩
  refine ⟨b, _, hp.through, hb, ?_⟩
  intro v hv hK
  exact List.mem_singleton.mp ((List.mem_append.mp hv).resolve_left (fun hm => ht v hm hK))

theorem Entrance.mono (hp : Entrance G S K y a p) {T : Finset V} (hs : S ⊆ T) :
    Entrance G T K y a p := ⟨hp.toPath.mono hs, hp.target, hp.only⟩

theorem Entrance.early (hp : Entrance G S K y a (t ++ z :: p)) :
    ∀ v ∈ t, v ∉ K := by
  intro v hv hk
  have he := hp.only v (List.mem_append_left _ hv) hk
  exact (List.nodup_append'.mp hp.nodup).2.2 hv (he.symm ▸ hp.toPath.suffix.end_mem)

/-- Switch from the first entrance to the second at the common vertex. -/
theorem Entrance.splice (hp : Entrance G S K y a (t ++ z :: p))
    (hq : Entrance G S K y b (l ++ z :: q)) (hd : List.Disjoint t (z :: q)) :
    Entrance G S K y b (t ++ z :: q) := by
  have hs := hq.toPath.suffix
  refine ⟨⟨List.nodup_append'.mpr ⟨(List.nodup_append'.mp hp.nodup).1, hs.nodup, hd⟩,
    List.isChain_split.mpr ⟨hp.toPath.through.chain, hs.chain⟩, ?_, ?_, ?_⟩,
    hq.target, ?_⟩
  · intro v hv
    exact (List.mem_append.mp hv).elim
      (fun h => hp.inside v (List.mem_append_left _ h)) (hs.inside v)
  · simpa using hp.first
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hs.last
  · intro v hv hk
    have hm := (List.mem_append.mp hv).resolve_left (fun h => hp.early v h hk)
    exact hq.only v (List.mem_append_right _ hm) hk

/-- Both first contacts are in the designated set. Distinct labels force
the two entrances to end at different vertices. -/
def TwoEntrances (G : V → V → Prop) (S K : Finset V) (y : V) (group : V → ι) : Prop :=
  ∃ (a b : V) (p q : List V), Entrance G S K y a p ∧ Entrance G S K y b q ∧
    group a ≠ group b ∧ ∀ v ∈ p, v ∈ q → v = y

private def Alternative (G : V → V → Prop) (S K : Finset V) (y : V)
    (group : V → ι) (b : V) (q : List V) : Prop :=
  ∃ c r, Entrance G S K y c r ∧ group c ≠ group b ∧ List.Disjoint r q

/-- Following the first branch that is hit lets us avoid the other branch. -/
private theorem use_hit {w : V}
    (hp : Entrance G S K y a (t ++ z :: p))
    (hr : Entrance G S K y c (l ++ w :: r))
    (hd : List.Disjoint p q) (hw : w ∈ p)
    (hclear : ∀ v ∈ l, v ∉ p ∧ v ∉ q) (hz : z ∉ l)
    (he : group a ≠ group b) : Alternative G S K y group b (z :: q) := by
  obtain ⟨i, j, rfl⟩ := List.append_of_mem hw
  have hz' : z ∉ i ++ w :: j := hp.toPath.suffix.nodup.notMem
  have hp' : Entrance G S K y a ((t ++ z :: i) ++ w :: j) := by
    simpa using hp
  have hd' : List.Disjoint l (w :: j) :=
    fun v hv h => (hclear v hv).1 (List.mem_append_right _ h)
  refine ⟨a, _, hr.splice hp' hd', he, ?_⟩
  intro v hv hm
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact hz hv
    exact (hclear v hv).2 hm
  · have hm' := List.mem_append_right i hv
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hz' hm'
    exact hd hm' hm

/-- The new path avoids the fork. If it hits neither branch we can use
it as it stands, choosing the branch whose label differs from its end. -/
private theorem bypass
    (hp : Entrance G S K y a (t ++ z :: p))
    (hq : Entrance G S K y b (t ++ z :: q))
    (hr : Entrance G S K y c r) (hz : z ∉ r)
    (he : group a ≠ group b) (hd : List.Disjoint p q) :
    Alternative G S K y group a (z :: p) ∨ Alternative G S K y group b (z :: q) := by
  by_cases h : ∃ v ∈ r, v ∈ p ∨ v ∈ q
  · obtain ⟨l, w, u, rfl, hw, hclear⟩ := first_contact (fun x => x ∈ p ∨ x ∈ q) h
    have hzl : z ∉ l := fun hm => hz (List.mem_append_left _ hm)
    rcases hw with hw | hw
    · exact Or.inr (use_hit hp hr hd hw
        (fun v hv => ⟨fun hm => hclear v hv (.inl hm), fun hm => hclear v hv (.inr hm)⟩)
        hzl he)
    · exact Or.inl (use_hit hq hr hd.symm hw
        (fun v hv => ⟨fun hm => hclear v hv (.inr hm), fun hm => hclear v hv (.inl hm)⟩)
        hzl he.symm)
  by_cases hca : group c = group a
  · refine Or.inr ⟨c, r, hr, fun hcb => he (hca.symm.trans hcb), ?_⟩
    intro v hv hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hz hv
    exact h ⟨v, hv, Or.inr hm⟩
  · refine Or.inl ⟨c, r, hr, hca, ?_⟩
    intro v hv hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hz hv
    exact h ⟨v, hv, Or.inl hm⟩

/-- The prefix of the first path containing all common vertices shortens
strictly at each recursive call. At a meeting at the root the proof ends. -/
private theorem shorten
    (avoid : ∀ z ∈ S, z ≠ y → ∃ c r, Entrance G S K y c r ∧ z ∉ r)
    {a b : V} {t p q : List V}
    (hp : Entrance G S K y a (t ++ p)) (hq : Entrance G S K y b q)
    (he : group a ≠ group b) (hd : List.Disjoint p q) :
    TwoEntrances G S K y group := by
  induction hlen : t.length using Nat.strong_induction_on generalizing t a b p q with
  | h n ih =>
  obtain ⟨l, z, r, rfl, hz, hr⟩ :=
    last_contact (fun x => x ∈ t ++ p) ⟨y, hq.start_mem, hp.start_mem⟩
  by_cases hzy : z = y
  · have hl : l = [] := by
      by_contra hne
      have hfirst := hq.first
      rw [List.head?_append_of_ne_nil _ hne] at hfirst
      have hy : y ∈ l := List.mem_of_mem_head? (by simp [hfirst])
      exact (List.nodup_append'.mp hq.nodup).2.2 hy (by simp [hzy])
    subst l
    refine ⟨a, b, _, _, hp, hq, he, ?_⟩
    intro v hv h
    rcases List.mem_cons.mp h with e | hm
    · exact e.trans hzy
    exact False.elim (hr v hm hv)
  have hzt : z ∈ t :=
    (List.mem_append.mp hz).resolve_right (fun h => hd h (List.mem_append_right _ (.head _)))
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hzt
  rw [List.append_assoc, List.cons_append] at hp hr
  have hsr : List.Disjoint s (z :: r) := by
    intro v hv hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (List.nodup_append'.mp hp.nodup).2.2 hv (.head _)
    exact hr v hm (List.mem_append_left _ hv)
  have hbranches : List.Disjoint (u ++ p) r :=
    fun v hv hm => hr v hm (List.mem_append_right _ (.tail _ hv))
  have hq' := hp.splice hq hsr
  obtain ⟨c, w, hw, hzc⟩ := avoid z (hq.inside z (List.mem_append_right _ (.head _))) hzy
  have hshort : s.length < n := by
    simp only [List.length_append, List.length_cons] at hlen
    omega
  rcases bypass hp hq' hw hzc he hbranches with ⟨d, m, hm, hne, hdis⟩ | ⟨d, m, hm, hne, hdis⟩
  · exact ih _ hshort hp hm hne.symm hdis.symm rfl
  · exact ih _ hshort hq' hm hne.symm hdis.symm rfl

theorem two_entrances_of_distinct
    (avoid : ∀ z ∈ S, z ≠ y → ∃ c r, Entrance G S K y c r ∧ z ∉ r)
    (hp : Entrance G S K y a p) (hq : Entrance G S K y b q)
    (he : group a ≠ group b) : TwoEntrances G S K y group := by
  apply shorten (t := p) (p := []) avoid _ hq he
  · simp
  · simpa using hp

/-- Once a group is removed, an entrance ending there can be extended
by any one arc into the remaining set. -/
theorem Entrance.extend {T : Finset V} (hp : Entrance G S K y a p)
    (ht : T ⊆ K) (ha : a ∉ T) (hc : c ∈ T) (hcs : c ∈ S) (e : G a c) :
    Entrance G S T y c (p ++ [c]) := by
  have hm : ∀ v ∈ p, v ∉ T := by
    intro v hv h
    exact ha (hp.only v hv (ht h) ▸ h)
  refine ⟨hp.toPath.snoc hcs e (fun h => hm c h hc), hc, ?_⟩
  intro v hv h
  exact List.mem_singleton.mp ((List.mem_append.mp hv).resolve_left (fun h' => hm v h' h))

/-- In the original direction, each nonsingleton group is a pair and
one of its two vertices sends to two distinct other groups. -/
def PairExits (G : V → V → Prop) (K : Finset V) (group : V → ι) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → group a = group b →
    (∀ v ∈ K, group v = group a → v = a ∨ v = b) ∧
    ∃ w, (w = a ∨ w = b) ∧ ∃ c ∈ K, ∃ d ∈ K,
      group c ≠ group a ∧ group d ≠ group a ∧ group c ≠ group d ∧ G w c ∧ G w d

variable [DecidableEq V]

/-- With two possible targets, one survives the deletion. Stop the path
to that survivor on first contact with the target set. -/
theorem entrances_avoiding (hsub : K ⊆ J) (hsize : 2 ≤ K.card)
    (access : ∀ z ∈ J, ∀ v ∈ J.erase z, ∃ p, Path G (insert y (J.erase z)) y v p) :
    ∀ z ∈ insert y J, z ≠ y → ∃ c r, Entrance G (insert y J) K y c r ∧ z ∉ r := by
  intro z hz hne
  have hzj := (Finset.mem_insert.mp hz).resolve_left hne
  have hc : 0 < (K.erase z).card := by
    have h : K.card - 1 ≤ (K.erase z).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
  obtain ⟨hvz, hvk⟩ := Finset.mem_erase.mp hv
  obtain ⟨p, hp⟩ := access z hzj v (Finset.mem_erase.mpr ⟨hvz, hsub hvk⟩)
  obtain ⟨c, r, hr⟩ := hp.enter hvk
  refine ⟨c, r, hr.mono (Finset.insert_subset_insert y (Finset.erase_subset _ _)), ?_⟩
  intro hm
  exact Finset.notMem_erase _ _ ((Finset.mem_insert.mp (hr.inside z hm)).resolve_left hne)

/-- Lemma de:entrances. First take two entrances with different last
vertices, without requiring disjointness. If their labels agree, remove
that pair and use two arcs from one entrance to reach different groups.
The shortening argument then provides simultaneous disjoint entrances. -/
theorem exists_two_entrances
    (hy : y ∉ J) (hsub : K ⊆ J) (hsize : 2 ≤ K.card)
    (access : ∀ z ∈ J, ∀ v ∈ J.erase z, ∃ p, Path G (insert y (J.erase z)) y v p)
    (exits : PairExits G K group) :
    ∃ T ⊆ K, K.card ≤ T.card + 2 ∧
      (T = K ∨ ∃ a ∈ K, ∀ v, v ∈ T ↔ v ∈ K ∧ group v ≠ group a) ∧
      TwoEntrances G (insert y J) T y group := by
  have avoid := entrances_avoiding hsub hsize access
  have hk : ∀ v ∈ K, v ∈ insert y J ∧ v ≠ y := by
    intro v hv
    exact ⟨Finset.mem_insert_of_mem (hsub hv), fun e => hy (e ▸ hsub hv)⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  obtain ⟨a, p, hp, _⟩ := avoid v (hk v hv).1 (hk v hv).2
  obtain ⟨b, q, hq, hab⟩ := avoid a (hk a hp.target).1 (hk a hp.target).2
  by_cases he : group a = group b
  · have hne : a ≠ b := fun e => hab (e.symm ▸ hq.end_mem)
    obtain ⟨pair, w, hw, c, hc, d, hd, hca, hda, hcd, ec, ed⟩ :=
      exits a hp.target b hq.target hne he
    let T := (K.erase a).erase b
    have ht : T ⊆ K :=
      (Finset.erase_subset b (K.erase a)).trans (Finset.erase_subset a K)
    have hmem : ∀ v, v ∈ T ↔ v ∈ K ∧ group v ≠ group a := by
      intro x
      constructor
      · intro hx
        obtain ⟨hxb, hxa⟩ := Finset.mem_erase.mp hx
        exact ⟨ht hx, fun eq => (pair x (ht hx) eq).elim (Finset.mem_erase.mp hxa).1 hxb⟩
      · rintro ⟨hx, hxg⟩
        have hxa : x ≠ a := fun e => hxg (congrArg group e)
        have hxb : x ≠ b := fun e => hxg ((congrArg group e).trans he.symm)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    have hct := (hmem c).mpr ⟨hc, hca⟩
    have hdt := (hmem d).mpr ⟨hd, hda⟩
    have hsize' : 2 ≤ T.card := by
      have hpair : ({c, d} : Finset V) ⊆ T := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact hct
        exact (Finset.mem_singleton.mp hm).symm ▸ hdt
      have hle := Finset.card_le_card hpair
      rwa [Finset.card_pair (show c ≠ d from fun e => hcd (congrArg group e))] at hle
    have hwout : w ∉ T := by
      intro hm
      apply ((hmem w).mp hm).2
      rcases hw with rfl | rfl
      · rfl
      · exact he.symm
    have hwpath : ∃ l, Entrance G (insert y J) K y w l := by
      rcases hw with rfl | rfl
      · exact ⟨p, hp⟩
      · exact ⟨q, hq⟩
    obtain ⟨l, hl⟩ := hwpath
    refine ⟨T, ht, ?_, Or.inr ⟨a, hp.target, hmem⟩, ?_⟩
    · have h1 : K.card - 1 ≤ (K.erase a).card := Finset.pred_card_le_card_erase
      have h2 : (K.erase a).card - 1 ≤ T.card := Finset.pred_card_le_card_erase
      omega
    · exact two_entrances_of_distinct (entrances_avoiding (ht.trans hsub) hsize' access)
        (hl.extend ht hwout hct (hk c hc).1 ec) (hl.extend ht hwout hdt (hk d hd).1 ed) hcd
  · exact ⟨K, fun _ h => h, by omega, Or.inl rfl, two_entrances_of_distinct avoid hp hq he⟩

end Jackson
