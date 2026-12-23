import Jackson.ExactRooted

/-!
# Lemma 17 for every permitted W, §5.3

Fix any cycle c of children of r. The proof uses precisely which positions
of c are covered by W. No tie-breaking rule is imposed on the minimum
degree vertex e, the approach to c or the path to its specified positions.
-/

namespace Jackson

open Finset

variable {V : Type*} {G : V → V → Prop} {S : Finset V}
    {y : V} {l t : List V}

/-- Open a cycle at the indicated position, keeping its cyclic order. -/
theorem Cycle.open_list (hc : Cycle G S (l ++ y :: t)) :
    ∃ b, Path G S y b (y :: (t ++ l)) := by
  obtain ⟨a,b,hp,e⟩ := hc
  by_cases he : l = []
  · subst l
    exact ⟨b,by simpa using hp.suffix⟩
  obtain ⟨s,w,rfl⟩ := (List.eq_nil_or_concat l).resolve_left he
  rw [List.concat_eq_append] at hp ⊢
  have pre : Path G S a w (s ++ [w]) := by
    refine ⟨(List.nodup_append.mp hp.nodup).1, hp.chain.left_of_append,
      fun v hv => hp.inside v (List.mem_append_left _ hv),?_,by simp⟩
    have := hp.first
    rwa [List.head?_append_of_ne_nil _ (by simp)] at this
  exact ⟨w,hp.suffix.append pre e (List.nodup_append'.mp hp.nodup).2.2.symm⟩

namespace Rooted

variable [DecidableEq V] {B J : Finset V} {r x z e w a b q : V}
    {D n C : ℕ} {W c : List V}

/-- If y is on c, reading c backwards starting at y places the two
predecessors first, even when they straddle the original list boundary. -/
def Covers (B : Finset V) (y : V) (c W : List V) : Prop :=
  (y ∉ c ∧ ∀ v ∈ c, v ∈ W) ∨
    ∃ l t a b u, c.reverse = l ++ y :: t ∧ t ++ l = b :: a :: u ∧
      (a ∈ B → a ∈ W) ∧ (b ∈ B → b ∈ W)

theorem Block.least_at (h : Block G S B r x y z D n C)
    (he : e ∈ B) (least : ∀ a ∈ B, (inNeighbors G S e).card ≤ (inNeighbors G S a).card) :
    Least G S B r x y z e D n C := by
  obtain ⟨v,hv⟩ := h.least_in
  exact ⟨h,he,least,(Nat.add_le_add_right (least _ hv.start) 17).trans hv.small⟩

theorem Block.cycle_length (h : Block G S B r x y z D n C)
    (hc : Cycle G (outNeighbors G S r) c) : 3 ≤ c.length := by
  obtain ⟨a,b,hp,edge⟩ := hc
  obtain ⟨ha,_,ax⟩ := mem_field.mp (h.toProfile.children_sub hp.start_in)
  obtain ⟨hb,_,bx⟩ := mem_field.mp (h.toProfile.children_sub hp.end_in)
  have ne : a ≠ b := by rintro rfl; exact h.noLoop a ha edge
  obtain ⟨v,p,rfl,tail,av,_⟩ := hp.uncons ne
  have vb : v ≠ b := by
    rintro rfl
    exact (h.opposite _ ha _ hb av edge).elim (fun e => ax e.1) (fun e => bx e.1)
  exact Nat.succ_le_succ (tail.two_vertices vb)

/-- The source of F−y is unique. -/
theorem Block.unique (h : Block G S B r x y z D n C) (other : Block G S J r x y z D n C) :
    B = J := by
  have sub (A L : Finset V) (first : Block G S A r x y z D n C)
      (second : Block G S L r x y z D n C) : A ⊆ L := by
    obtain ⟨v,hv,hl⟩ := first.intersect second
    intro w hw
    obtain ⟨p,hp⟩ := first.strongB w hw v hv
    apply hp.reverse.propagate (fun u => u ∈ L) hl _ w hp.reverse.end_mem
    intro i _ j hj edge _ hi
    exact (second.source j (first.sub hj) i hi edge).resolve_right (fun e => first.noy (e ▸ hj))
  exact Subset.antisymm (sub _ _ h other) (sub _ _ other h)

/-- The immediate successor of y lies in B if y is on the fixed cycle. -/
theorem Block.successor (h : Block G S B r x y z D n C)
    (hc : Cycle G (outNeighbors G S r) (l ++ y :: t)) (next : t ++ l = a :: W) :
    a ∈ B := by
  obtain ⟨v,hp⟩ := hc.open_list
  rw [next] at hp
  have tail := Path.suffix (p := [y]) hp
  obtain ⟨b,hb,hbB⟩ := h.hits hc (h.cycle_length hc)
  have mem : b ∈ a :: W := by
    rw [← next]
    rcases List.mem_append.mp hb with hl | hy
    · exact List.mem_append_right _ hl
    exact List.mem_append_left _ ((List.mem_cons.mp hy).resolve_left (fun e => h.noy (e ▸ hbB)))
  have rest : Path G ((fieldSet S r x).erase y) a v (a :: W) :=
    { tail with inside := fun i hi =>
        mem_erase.mpr ⟨fun e => hp.nodup.notMem (e ▸ hi),
          h.toProfile.children_sub (tail.inside i hi)⟩ }
  by_contra hn
  have off : ∀ i ∈ a :: W, i ∉ B := by
    apply rest.propagate (fun i => i ∉ B) hn
    intro i hi j _ edge _ miss hit
    obtain ⟨ne,inside⟩ := mem_erase.mp hi
    exact (h.source i inside j hit edge).elim miss ne
  exact off b mem hbB

/-- Existence of W for the specified cycle and minimum-degree start. -/
theorem Least.choose_cover (h : Least G S B r x y z e D n C)
    (hc : Cycle G (outNeighbors G S r) c) : ∃ w W, Path G B e w W ∧ Covers B y c W := by
  have len := h.toBlock.cycle_length hc
  by_cases hy : y ∈ c
  case neg =>
    have inside := h.toBlock.cycle_inside hc len hy
    have hcb := hc.restrict inside
    obtain ⟨a,_,hp,_⟩ := hc
    obtain ⟨l,hl⟩ := h.strongB e h.start a (inside a hp.start_mem)
    obtain ⟨w,_,m,hm,_,_,cover,_⟩ :=
      hcb.reverse.before hl.reverse (List.mem_reverse.mpr hp.start_mem)
    exact ⟨w,_,hm.reverse,.inl ⟨hy,fun v hv =>
      List.mem_reverse.mpr (cover v (List.mem_reverse.mpr hv))⟩⟩
  obtain ⟨l,t,eq⟩ := List.mem_iff_append.mp (List.mem_reverse.mpr hy)
  have rev := hc.reverse
  rw [eq] at rev
  have big : 2 ≤ (t ++ l).length := by
    have he : c.reverse.length = c.length := List.length_reverse
    rw [eq,List.length_append,List.length_cons] at he
    rw [List.length_append]
    omega
  obtain ⟨v,path⟩ := rev.open_list
  generalize he : t ++ l = m at big path
  cases m with
  | nil => simp at big
  | cons b m =>
    cases m with
    | nil => simp at big
    | cons a m =>
      have edge : G a b := (List.isChain_cons_cons.mp
        (List.isChain_cons_cons.mp path.chain).2).1
      obtain ⟨w,W,hp,ha,hb⟩ := h.through_two edge
      exact ⟨w,W,hp,.inr ⟨l,t,a,b,m,eq,he,ha,hb⟩⟩

theorem Least.covered_exit (h : Least G S B r x y z e D n C)
    (hc : Cycle G (outNeighbors G S r) c) (hp : Path G B e w W)
    (cover : Covers B y c W) (hq : q ∈ B) (send : Sends G S B r x q) : q ∈ W := by
  rcases cover with ⟨_,all⟩ | ⟨l,t,a,b,u,eq,he,ha,hb⟩
  · exact h.exits_if_cover hc (h.toBlock.cycle_length hc) hp all hq send
  have rev := hc.reverse
  rw [eq] at rev
  obtain ⟨v,path⟩ := rev.open_list
  rw [he] at path
  have tri : Path (flip G) (outNeighbors G S r) y a [y,b,a] :=
    Path.through (t := [y,b]) (p := u) path
  have route : Path G (fieldSet S r x) a y [a,b,y] :=
    tri.reverse.mono h.toProfile.children_sub
  by_contra hn
  have allow := h.allowed_after hp hq send hn
  have sub : leftOver G B W q ⊆ fieldSet S r x := (left_sub.trans sdiff_subset).trans h.sub
  refine h.toProfile.no_y_route sub allow route (mem_outNeighbors.mp tri.end_in).2
    (by simp) ?_
  intro i hi hm
  obtain ⟨hib,hin⟩ := mem_sdiff.mp (left_sub hm)
  simp at hi
  rcases hi with rfl | rfl | rfl
  · exact hin (List.mem_toFinset.mpr (ha hib))
  · exact hin (List.mem_toFinset.mpr (hb hib))
  exact h.noy hib

end Rooted
open Rooted

/-- Lemma 17 for every choice allowed in the paper. W may be any simple
path with the required coverage. The long approach stays in B after r. -/
theorem lemma17 [DecidableEq V] {B : Finset V} {r x z e w : V} {D n C : ℕ} {W c : List V}
    (h : Block G S B r x y z D n C) (he : e ∈ B)
    (least : ∀ a ∈ B, (inNeighbors G S e).card ≤ (inNeighbors G S a).card)
    (hc : Cycle G (outNeighbors G S r) c) (hp : Path G B e w W) (cover : Covers B y c W) :
    (∀ q ∈ B, Sends G S B r x q → q ∈ W) ∧
    ∀ q ∈ B, (∃ v ∈ rest S B r x y, G q v) →
      ∃ l, Path G S r q (r :: l) ∧ (∀ v ∈ l, v ∈ B) ∧ D-1 ≤ (r :: l).length := by
  refine ⟨fun _ hq => (h.least_at he least).covered_exit hc hp cover hq,?_⟩
  rintro q hq ⟨v,hv,edge⟩
  obtain ⟨ne,inside,off⟩ := mem_rest.mp hv
  obtain ⟨l,hl,len⟩ := h.long_to_exit hq inside off ne edge
  obtain ⟨m,rfl⟩ := List.head?_eq_some_iff.mp hl.first
  refine ⟨m,hl.mono (insert_subset_iff.mpr ⟨h.root,h.inS⟩),?_,by omega⟩
  intro i hi
  exact (mem_insert.mp (hl.inside i (.tail _ hi))).resolve_left
    (fun e => hl.nodup.notMem (e ▸ hi))

end Jackson
