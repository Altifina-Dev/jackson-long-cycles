import Jackson.Component

/-! Removing the terminal condition in the second class of the minimum. -/

namespace Jackson.Circle

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S T Z : Finset V}
  {x y v : V} {p q : List V} {a d i : ℕ} {α β : V → ℕ}

def Exit (G : V → V → Prop) (S : Finset V) (β : V → ℕ) (q : List V) (i : ℕ) : Prop :=
  ∃ (hi : i < q.length) (y : V) (t : List V), β y = 2 ∧
    Path G S q[i] y (q[i] :: t) ∧ List.Disjoint q t

theorem exit_from (sub : T ⊆ S) (hx : x ∈ q) (hp : Path G T x y p) (hy : β y = 2) :
    ∃ i, Exit G S β q i ∧ ∃ h : i < q.length, q[i] ∈ T := by
  obtain ⟨z, hz, l, hl, miss⟩ := hp.depart (List.mem_toFinset.mpr hx)
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
  exact ⟨i, ⟨hi, y, l, hy, hl.mono sub,
    fun _ h h' => miss _ h' (List.mem_toFinset.mpr h)⟩, hi, hl.start_in⟩

/-- An eligible path with a child-closed set left over. -/
def Reserve (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (a d : ℕ)
    (p : List V) : Prop :=
  ∃ x y Z, Path G S x y p ∧ α x = a ∧ β y = 2 ∧ Z ⊆ S \ p.toFinset ∧
    Closed G (S \ p.toFinset) Z ∧ (∀ z ∈ Z, β z < 2) ∧ 2*d ≤ a + p.length + Z.card

theorem Second.reserve (B : Second G S α β d v) (hq : Path G S x y q)
    (hx : α x = a) (hlong : 2*d ≤ a + q.length) : ∃ p, Reserve G S α β a d p := by
  obtain ⟨r, hr⟩ := B.reach x hq.start_in
  obtain ⟨j, hj, _⟩ := exit_from (S := S) Subset.rfl hq.start_mem hr B.full
  obtain ⟨i, ⟨hi, w, t, hw, ht, dis⟩, best⟩ :=
    longest_of_bounded (Exit G S β q) id q.length ⟨j, hj⟩ (by
      rintro i ⟨hi, _⟩
      exact hi.le)
  let p := q.take (i + 1) ++ t
  have hp : Path G S x w p := (prefix_path hq hi).continueTo ht
    (fun _ hz => dis (List.take_subset _ _ hz))
  let X := S \ p.toFinset
  let Z := X.filter (fun z => ∀ y r, Path G X z y r → β y ≠ 2)
  have sub : Z ⊆ X := filter_subset _ _
  have small (z) (hz : z ∈ Z) : β z < 2 := by
    have hne := (mem_filter.mp hz).2 z [z] (Path.singleton (sub hz))
    have := B.cap z (mem_sdiff.mp (sub hz)).1
    omega
  have closed : Closed G X Z := by
    intro z hz y hy e
    refine mem_filter.mpr ⟨hy, ?_⟩
    intro b r hr
    obtain ⟨l, hl⟩ := hr.reach_cons (sub hz) e
    exact (mem_filter.mp hz).2 b l hl
  have tail : (q.drop (i + 1)).toFinset ⊆ Z := by
    intro z hz
    have htail := List.mem_toFinset.mp hz
    have hqz := List.drop_subset _ _ htail
    have hzX : z ∈ X := by
      refine mem_sdiff.mpr ⟨hq.inside z hqz, ?_⟩
      intro h
      rcases List.mem_append.mp (List.mem_toFinset.mp h) with hpre | ht
      · exact prefix_suffix_disjoint hq.nodup le_rfl hpre htail
      · exact dis hqz ht
    refine mem_filter.mpr ⟨hzX, ?_⟩
    intro b l hl hb
    obtain ⟨k, hk, hlt, hX⟩ := exit_from (T := X) (S := S) sdiff_subset hqz hl hb
    have hk' : k ≤ i := best _ hk
    have hin : q[k] ∈ q.take (i + 1) := by
      have hlen : k < (q.take (i + 1)).length := by rw [List.length_take]; omega
      have := List.getElem_mem hlen
      rwa [List.getElem_take] at this
    exact (mem_sdiff.mp hX).2 (List.mem_toFinset.mpr (List.mem_append_left _ hin))
  refine ⟨p, x, w, Z, hp, hx, hw, sub, closed, small, ?_⟩
  have := card_le_card tail
  rw [List.toFinset_card_of_nodup (hq.nodup.sublist (List.drop_sublist _ _)),
    List.length_drop] at this
  unfold p
  rw [List.length_append, List.length_take_of_le hi]
  omega

/-- An extension keeping every old vertex loses at most the length
increase from the reserve. -/
theorem Reserve.extend (h : Reserve G S α β a d p)
    (hq : Path G S x y q) (hx : α x = a) (hy : β y = 2)
    (keep : ∀ z ∈ p, z ∈ q) : Reserve G S α β a d q := by
  obtain ⟨u, w, Z, hp, _, _, sub, closed, small, bound⟩ := h
  have incl : p.toFinset ⊆ q.toFinset :=
    fun _ h => List.mem_toFinset.mpr (keep _ (List.mem_toFinset.mp h))
  have sub' : Z \ q.toFinset ⊆ S \ q.toFinset := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (sub hz)).1, hn⟩
  refine ⟨x, y, Z \ q.toFinset, hq, hx, hy, sub', ?_, fun z hz => small z (mem_sdiff.mp hz).1, ?_⟩
  · intro z hz w hw e
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨closed z (mem_sdiff.mp hz).1 w
      (mem_sdiff.mpr ⟨hw, fun h => hn (incl h)⟩) e, hn⟩
  · have lost : Z ∩ q.toFinset ⊆ q.toFinset \ p.toFinset := by
      intro z hz
      obtain ⟨hz, hq⟩ := mem_inter.mp hz
      exact mem_sdiff.mpr ⟨hq, (mem_sdiff.mp (sub hz)).2⟩
    have := card_le_card lost
    rw [card_sdiff_of_subset incl, List.toFinset_card_of_nodup hq.nodup,
      List.toFinset_card_of_nodup hp.nodup] at this
    have := card_le_card incl
    rw [List.toFinset_card_of_nodup hq.nodup, List.toFinset_card_of_nodup hp.nodup] at this
    rw [card_sdiff, inter_comm]
    omega

/-- The reserve cannot survive deletion of a longest eligible path. -/
theorem Second.free (B : Second G S α β d v) (H : Charged G S α β d)
    (hm : Minimum G d S.card) (ho : Oriented G) (hd : 0 < d)
    (ha : 0 < a) (hmax : ∀ x ∈ S, α x ≤ a)
    (hx : α x = a) (hq : Path G S x y q) : a + q.length < 2*d := by
  by_contra hn
  obtain ⟨p, hr, best⟩ := longest_of_bounded (Reserve G S α β a d) List.length S.card
    (B.reserve hq hx (by omega)) (by rintro _ ⟨_, _, _, h, _⟩; exact h.card_bound)
  have hr' := hr
  obtain ⟨u, w, Z, hp, hu, hw, sub, closed, small, bound⟩ := hr
  have ht := H.test hp (by omega) (by omega)
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨F, D, he, hα, hβ, _, hb, hN⟩ :=
    H.select ho ha (by decide : 0 < 2) hmax B.cap hp hu hw
      (fun _ _ _ h hu hv keep => best _ (hr'.extend h hu hv keep))
  have sub' : Z ⊆ D.remainder := by unfold Deletion.remainder; rwa [he]
  have cl' : Closed G D.remainder Z := by unfold Deletion.remainder; rwa [he]
  have hd' : Charged G S D.α D.β d := by rwa [hα, hβ]
  have full : ∀ x ∈ Z, d ≤ (outNeighbors G S x).card + D.β x := by
    intro x h
    rw [hβ]
    exact H.outdegree x (D.sub (sub' h)) (small x h)
  obtain ⟨A, k, hzA, reg⟩ := D.part hd' hN hm hd (B.strong hm hd H) sub' cl' full hz
  have h := (reg.contacts hzA).2.1
  rw [hβ, hb] at h
  exact (small z hz).ne h

/-- The second class gives the asymmetric path target with no
restriction on the final vertex for maximum-charge starts. -/
theorem Second.target (B : Second G S α β d v) (H : Charged G S α β d)
    (hm : Minimum G d S.card) (ho : Oriented G) (hd : 0 < d) :
    ∃ a, Target G S v α d a := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image S α ⟨v, B.root⟩
  obtain ⟨y, p, hy, hp⟩ := H.starts v B.root
  have pos := hy.trans_le (hmax y hp.start_in)
  refine ⟨α x, ho, B.strong hm hd H, ?_, B.root, pos, hmax, ⟨x, hx, rfl⟩,
    H.indegree, fun _ _ h hq => B.bound hq h, fun _ _ _ h hq => B.free H hm ho hd pos hmax h hq⟩
  have := degree_bound ho B.root
  have := H.indegree v B.root
  by_contra hn
  have := B.bound (Path.singleton B.root) (by omega)
  simp only [List.length_singleton] at this
  omega

end Jackson.Circle
