import Jackson.ExactRootedExits

/-!
# The two exterior paths in §5.4

The prescribed segment p occurs literally in the returned list. The
argument works for every pair of distinct parents chosen in B, for
every admissible path to z, including the singleton.
-/

namespace Jackson.Rooted

open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B : Finset V}
    {r x y z e a b t v d : V} {D n C : ℕ} {p l : List V}

namespace Prescription
local notation "T" => insert r (insert x B)
local notation "M" => merge G x y a b

/-- All vertices reach the new root through a chosen sender. -/
theorem merge_strong (h : Prescription G S B r x y z e a b t D n C p) : Strong M T := by
  have hr : r ∈ T := mem_insert_self _ _
  have hx : x ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have ex : M x r := .inl ⟨.inl h.edge,h.distinct.symm⟩
  have back (u) (hu : u ∈ T) : ∃ q, Path M T u r q := by
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨_,Path.singleton hr⟩
    rcases mem_insert.mp hu with rfl | hb
    · exact (Path.singleton hx).reach_snoc hr ex
    obtain ⟨q,hq⟩ := h.strongB u hb a h.left
    have old : Path M B u a q := hq.change_arcs (by
      intro _ _ i hi _ ed
      exact .inl ⟨.inl ed,fun he => h.toBlock.noX (he ▸ hq.inside i hi)⟩)
    have sub : B ⊆ T := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    obtain ⟨_,hp⟩ := (old.mono sub).reach_snoc hx (.inr ⟨.inl rfl,rfl⟩)
    exact hp.reach_snoc hr ex
  intro u hu v hv
  obtain ⟨_,p₁⟩ := back u hu
  obtain ⟨_,p₂⟩ := h.merge_reaches v hv
  exact p₁.reach_append p₂

/-- The failed test occurs at a common child of x and y, with old degree D. -/
theorem failed_child (h : Prescription G S B r x y z e a b t D n C p) :
    ∃ i ∈ B, G y i ∧ G x i ∧ (inNeighbors G S i).card = D ∧
      ∃ l, Path M T i r l ∧ D ≤ l.length := by
  by_contra no
  apply h.violation
  intro i l ir hl
  by_contra! fail
  by_cases ix : i = x
  · subst i
    rw [return_two h.one ir hl,h.pair] at fail
    exact (min_le_right D 2).not_gt fail
  have hi := (mem_insert.mp ((mem_insert.mp hl.start_in).resolve_left ir)).resolve_left ix
  obtain ⟨q,hq,len,inside⟩ := h.lift_return hi hl
  have old := h.floor ir hq
  have loss := h.loss hi
  have ed : G y i := by
    by_contra miss
    have sub : inNeighbors G S i ⊆ inNeighbors M T i := by
      intro w hw
      exact (mem_insert.mp (h.retain hi hw)).resolve_left
        (fun he => miss (he ▸ (mem_inNeighbors.mp hw).2))
    have := card_le_card sub
    omega
  have child : G x i := by
    by_contra miss
    have new : x ∈ inNeighbors M T i := mem_inNeighbors.mpr
      ⟨mem_insert_of_mem (mem_insert_self _ _),.inl ⟨.inr ⟨rfl,ed⟩,ix⟩⟩
    have sub : inNeighbors G S i ⊆ insert y ((inNeighbors M T i).erase x) := by
      intro w hw
      rcases mem_insert.mp (h.retain hi hw) with he | hm
      · exact mem_insert.mpr (.inl he)
      exact mem_insert_of_mem (mem_erase.mpr
        ⟨fun e => miss (e ▸ (mem_inNeighbors.mp hw).2),hm⟩)
    have est := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_erase_of_mem new] at est
    have pos := card_pos.mpr (show (inNeighbors M T i).Nonempty from ⟨x,new⟩)
    omega
  exact no ⟨i,hi,ed,child,by omega,l,hl,by omega⟩

/-- Expand the final step of a given return. The prefix inside B ends
at one of the two specified vertices. -/
theorem expand_return (h : Prescription G S B r x y z e a b t D n C p) (hv : v ∈ B)
    (hp : Path M T v r l) :
    ∃ i g, (i = a ∨ i = b) ∧ Path G B v i g ∧ G i t ∧
      Path G S v r (g ++ p ++ [x] ++ [r]) ∧ (g ++ p ++ [x] ++ [r]).length = l.length+p.length := by
  obtain ⟨_,vr,vx⟩ := mem_field.mp (h.sub hv)
  obtain ⟨u,f,rfl,hf,ur,off⟩ := hp.unsnoc vr
  have ux := h.one u hf.end_in ur
  subst u
  obtain ⟨i,g,rfl,hg,ix,away⟩ := hf.unsnoc vx
  have rel : G i t := by
    rcases (ix.resolve_left (fun he => he.2 rfl)).1 with he | he
    · exact he.symm ▸ h.firstEdge
    exact he.symm ▸ h.secondEdge
  have inside : ∀ w ∈ g, w ∈ B := by
    intro w hw
    have wr : w ≠ r := fun he => off (List.mem_append_left _ (he ▸ hw))
    have wx : w ≠ x := fun he => away (he ▸ hw)
    exact (mem_insert.mp ((mem_insert.mp (hg.inside w hw)).resolve_left wr)).resolve_left wx
  have original : Path G B v i g := {merge_old hg away with inside := inside}
  have dis : List.Disjoint g p := fun w hw hm =>
    (mem_sdiff.mp (h.route.inside w hm)).2 (inside w hw)
  have full := (original.mono h.sub).append (h.route.mono sdiff_subset) rel dis
  exact ⟨i,g,(ix.resolve_left (fun he => he.2 rfl)).1,original,rel,
    h.toProfile.finish full h.toProfile.right_parent.2,by simp [List.length_append]; omega⟩

/-- Display (22), with p left unchanged. -/
theorem exact_return (h : Prescription G S B r x y z e a b t D n C p) :
    ∃ v i g, G y v ∧ Path G B v i g ∧ (i = a ∨ i = b) ∧ G i t ∧
      Path G S y r (y :: (g ++ p ++ [x] ++ [r])) ∧
      D + 2 ≤ (y :: (g ++ p ++ [x] ++ [r])).length := by
  obtain ⟨v,hv,ed,_,_,l,hl,len⟩ := h.failed_child
  obtain ⟨i,g,hi,hg,rel,hq,eq⟩ := h.expand_return hv hl
  obtain ⟨ys,yr,yx⟩ := mem_field.mp h.toProfile.left_parent.1
  have off : y ∉ g ++ p ++ [x] ++ [r] := by
    have hy : y ∉ g := fun hm => h.noy (hg.inside _ hm)
    simp [hy,h.avoids,yr,yx]
  have pos := h.route.positive
  exact ⟨v,i,g,ed,hg,hi,rel,hq.cons ys ed off,by rw [List.length_cons]; omega⟩

end Prescription

/-- The set T in §5.4. -/
noncomputable def Starts (G : V → V → Prop) (S B : Finset V) (r x y : V) (D : ℕ) :=
  (rest S B r x y).filter (fun t =>
    (inNeighbors G S t).card < D ∧ 2 ≤ (inNeighbors G B t).card)

/-- Any two of the available parents may be prescribed before the lift. -/
theorem Least.prescribed_path (h : Least G S B r x y z e D n C)
    (_ht : t ∈ Starts G S B r x y D) (hp : Path G (rest S B r x y) t z p)
    (ha : a ∈ inNeighbors G B t) (hb : b ∈ inNeighbors G B t) (ne : a ≠ b) :
    ∃ v i g, G y v ∧ Path G B v i g ∧ (i = a ∨ i = b) ∧ G i t ∧
      Path G S y r (y :: (g ++ p ++ [x] ++ [r])) ∧
      D + 2 ≤ (y :: (g ++ p ++ [x] ++ [r])).length := by
  obtain ⟨ha,eda⟩ := mem_inNeighbors.mp ha
  obtain ⟨hb,edb⟩ := mem_inNeighbors.mp hb
  have pr : Prescription G S B r x y z e a b t D n C p :=
    ⟨h,h.five_at_e,ha,hb,ne,eda,edb,hp.mono rest_sub,
      fun hm => (mem_rest.mp (hp.inside y hm)).1 rfl⟩
  exact pr.exact_return

/-- Equation (21), for either terminal and any choice of erased vertex. -/
theorem Block.count21 (h : Block G S B r x y z D n C)
    (m : MaxReturn G (exterior S B r x) d t v p) (len : 2 ≤ p.length) :
    (inNeighbors G S t).card ≤ (inNeighbors G B t).card + p.length + allowance G r t 1 := by
  have := exterior_count G S B r x t
  have := h.on_path_bound m len
  omega

/-- All longest paths to z, including the singleton case. -/
theorem Least.longest_z (h : Least G S B r x y z e D n C)
    (path : Path G (rest S B r x y) t z p)
    (best : ∀ a q, Path G (rest S B r x y) a z q → q.length ≤ p.length) :
    t ∈ Starts G S B r x y D := by
  have m : MaxReturn G (exterior S B r x) y t z p := ⟨path,best⟩
  have hz := path.end_in
  refine mem_filter.mpr ⟨path.start_in,?_⟩
  have hno : y ∉ p := fun hm => (Finset.mem_erase.mp (m.path.inside _ hm)).1 rfl
  by_cases len : 2 ≤ p.length
  · obtain ⟨hl, hj, _⟩ := h.start_bounds m (fun hm => False.elim (hno hm))
      h.toProfile.right_parent.2 len
    exact ⟨hl, hj⟩
  have he : t = z := by
    by_contra hn
    exact len (m.path.two_vertices hn)
  subst t
  have hl := h.low
  have h4 := h.four
  have hzs := (mem_field.mp (mem_rest.mp hz).2.1).1
  have hn : ¬ G r z := by
    intro e
    have := (h.toMinimum.children h.error hzs e).1
    omega
  have sub : inNeighbors G (exterior S B r x) z ⊆ {y} := by
    intro a ha
    rcases m.parent ha with he | hm
    · exact Finset.mem_singleton.mpr he
    rw [m.path.same_ends] at hm
    exact False.elim (h.noLoop z hzs (List.mem_singleton.mp hm ▸ (mem_inNeighbors.mp ha).2))
  have hle := Finset.card_le_card sub
  rw [Finset.card_singleton] at hle
  have hd := exterior_count G S B r x z
  simp only [allowance, hn, ite_false] at hd
  omega

/-- All longest paths entering y from K. Taking d = r permits all of K. -/
theorem Least.longest_y (h : Least G S B r x y z e D n C)
    (ht : t ∈ rest S B r x y) (path : Path G ((exterior S B r x).erase d) t y p)
    (best : ∀ a ∈ rest S B r x y, ∀ q,
      Path G ((exterior S B r x).erase d) a y q → q.length ≤ p.length) :
    t ∈ Starts G S B r x y D ∧ (inNeighbors G S t).card + 2 ≤ (inNeighbors G S e).card := by
  have len := path.two_vertices (mem_rest.mp ht).1
  have m : MaxReturn G (exterior S B r x) d t y p := by
    refine ⟨path,?_⟩
    intro a q hq
    by_cases he : a = y
    · subst a
      rw [hq.same_ends,List.length_singleton]
      omega
    exact best a (mem_erase.mpr ⟨he,(mem_erase.mp hq.start_in).2⟩) q hq
  obtain ⟨low,two,cap⟩ := h.start_bounds m (fun _ => rfl) h.toProfile.left_parent.2 len
  exact ⟨mem_filter.mpr ⟨ht,low,two⟩,cap⟩

theorem Least.full_degree_y (h : Least G S B r x y z e D n C) :
    (inNeighbors G S y).card = D ∧ 2 ≤ (inNeighbors G (rest S B r x y) y).card := by
  obtain ⟨hy,yr,_⟩ := mem_field.mp h.toProfile.left_parent.1
  have cap := h.toMinimum.exact_order h.error hy yr
  have same : inNeighbors G (rest S B r x y) y = inNeighbors G (exterior S B r x) y := by
    ext v
    simp only [mem_inNeighbors,rest,mem_erase]
    exact ⟨fun hm => ⟨hm.1.2,hm.2⟩,fun hm =>
      ⟨⟨fun he => h.noLoop _ hy (he ▸ hm.2),hm.1⟩,hm.2⟩⟩
  rw [same]
  have := h.y_full
  have := h.y_parents
  have := h.small
  omega

/-- The two disjoint paths constructed before the final contradiction. -/
theorem Least.two_disjoint (h : Least G S B r x y z e D n C) :
    ∃ t ∈ Starts G S B r x y D, ∃ u ∈ Starts G S B r x y D,
      ∃ p q, Path G (exterior S B r x) t y p ∧ Path G (rest S B r x y) u z q ∧
        List.Disjoint p q := by
  let Y := exterior S B r x
  let K := rest S B r x y
  let T := K.filter (fun v =>
    (inNeighbors G S v).card < D ∧ 2 ≤ (inNeighbors G B v).card)
  have ht : T ⊆ Y := (Finset.filter_subset _ _).trans rest_sub
  have hr : r ∉ Y := fun hm => (mem_field.mp (exterior_sub hm)).2.1 rfl
  have hy : y ∈ Y := h.toBlock.y_exterior
  have hz : z ∈ Y := rest_sub h.z_rest
  have hmany : 1 < (inNeighbors G Y y).card := by
    have := h.y_full
    have := h.small
    have := h.y_parents
    unfold Y
    omega
  have avoid : ∀ a ∈ Y, ∃ t ∈ T, ∃ v p, (v = y ∨ v = z) ∧ Path G (Y.erase a) t v p := by
    intro a _
    by_cases he : a = y
    · subst a
      obtain ⟨t, p, hp, low, count⟩ := h.path_z h.z_rest
      exact ⟨t, Finset.mem_filter.mpr ⟨hp.start_in, low, count⟩, z, p, .inr rfl, hp⟩
    obtain ⟨v, hv, hva⟩ := Finset.exists_mem_ne hmany a
    obtain ⟨hv, ev⟩ := mem_inNeighbors.mp hv
    have hvy : v ≠ y := fun e => h.noLoop y (mem_field.mp (exterior_sub hy)).1 (e ▸ ev)
    have hvk : v ∈ K := Finset.mem_erase.mpr ⟨hvy, hv⟩
    obtain ⟨t, ht, p, hp, low, count, _⟩ := h.path_y he ⟨v, hvk, hva, ev⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, low, count⟩, y, p, .inl rfl, hp⟩
  obtain ⟨t, hty, u, huz, p, q, hp, hq, dis⟩ :=
    two_paths hr ht hy hz h.different avoid
  have hq' : Path G K u z q := by
    refine { hq with inside := ?_ }
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => dis hp.end_mem (e ▸ ha), hq.inside a ha⟩
  exact ⟨t,hty,u,huz,p,q,hp,hq',dis⟩

end Jackson.Rooted
