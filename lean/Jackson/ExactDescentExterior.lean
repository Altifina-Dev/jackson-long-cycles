import Jackson.ExactDescent

/-!
# The two entrances and extension of the path of parents (§2.4)

Keep the actual two paths and their interiors. A meeting would give a
smaller candidate with list P followed by the approach from u to y and
the extended entrance, using y once. The proof tests every prefix of
that list.
-/

namespace Jackson.ExactDescent
open Finset
variable {V ι : Type*} [DecidableEq V] {G : V → V → Prop} {W S T J K : Finset V}
  {α : V → ℕ} {u v r x y z b g : V} {d A C f L : ℕ} {p q l t B Q : List V}
  {group : V → ι}

theorem approach_join {M : ℕ} (a : Access G S J u y d M)
    (hl : Path G S u y l) (hb : Path G (insert y J) y b B) :
    Path G S u b (l ++ B.tail) ∧ (l ++ B.tail).length + 1 = l.length + B.length ∧
    ∀ z ∈ l ++ B.tail, z ∈ J → z ∈ B := by
  obtain ⟨s,rfl⟩ := List.head?_eq_some_iff.mp hb.first
  have avoid := hl.avoids_region (J := J) (fun h => (mem_erase.mp (a.sub h)).1 rfl) a.only
  have sub : insert y J ⊆ S := insert_subset_iff.mpr ⟨a.parent,a.in_S⟩
  have dis : List.Disjoint l s := by
    intro w hw hs
    have := mem_insert.mp (hb.inside w (.tail _ hs))
    exact avoid w hw (this.resolve_left fun he => hb.nodup.notMem (he ▸ hs))
  refine ⟨hl.continueTo (hb.mono sub) dis, by simp [Nat.add_assoc], ?_⟩
  intro z hz hj
  exact .tail _ ((List.mem_append.mp hz).resolve_left (fun hm => avoid z hm hj))

variable (h : Qualifies G W α d A C S u p) (wt : Target G W r α d A)
  (hm : Least G W α d A C S) (tr : Trimmed G α A S p)
  (a : Access G S J u y d (A+p.length))

include h wt hm tr a in
/-- Include the approach from u when estimating how long the extension can be. -/
theorem Qualifies.entrance_bound (hl : Path G S u y l) (sub : K ⊆ J)
    (hb : Entrance G (insert y J) K y b B) (hq : Path G K b g q)
    (len : f ≤ q.length) (he : f + L = 2*d) :
    A + p.length + l.length + B.length ≤ L+1 := by
  obtain ⟨t,ht,eq,_⟩ := hb.follow (sub.trans (subset_insert _ _)) hq
  obtain ⟨hp,eq',_⟩ := approach_join a hl ht
  have := h.free wt List.prefix_rfl (h.last hm tr) hp
  omega

variable {B' P : List V}

include wt a in
/-- The two tests on P' use the final group of its entrance differently. -/
theorem test_extended (R : ReturnData G S J K T y v g b B q (A+p.length) f L)
    (he : f + L = 2*d) (small : 2*L+1 ≤ d)
    (start : Start G W α A P) (sub : J ⊆ W)
    (ordered : P.Pairwise (fun i j => i ∈ K → j ∈ K))
    (short : A + P.length ≤ L+1) (meet : ∀ z ∈ P, z ∈ J → z ∈ B)
    {I : List V} (hpre : t <+: P) (e : Sends G α A t x) (hi : Path G T x v I) :
    A + t.length + I.length ≤ d := by
  have ord := ordered.sublist hpre.sublist
  by_cases hits : ∃ w ∈ t, w ∈ K
  · obtain ⟨w,hw,hk⟩ := hits
    obtain ⟨s,c,eq⟩ := (List.eq_nil_or_concat t).resolve_left (by rintro rfl; simp at hw)
    rw [List.concat_eq_append] at eq
    subst t
    have ck : c ∈ K := by
      rcases List.mem_append.mp hw with hs | hw
      · exact (List.pairwise_append.mp ord).2.2 w hs c (.head _) hk
      exact List.mem_singleton.mp hw ▸ hk
    have cb := meet c (hpre.subset (by simp)) (R.base ck)
    obtain ⟨l',hl,len⟩ := R.long c cb ck
    obtain ⟨q',hq,le,_⟩ := R.extend hi hl len
    have cap := a.ceiling ⟨x,c,hq,sends_snoc.mp e⟩
    have := hpre.length_le
    omega
  obtain ⟨l',hl,len⟩ := R.long b R.approach.end_mem R.last
  obtain ⟨q',hq,le,clear⟩ := R.extend hi hl len
  have dis : List.Disjoint t q' := fun w hw hr =>
    hits ⟨w,hw,clear w hr (meet w (hpre.subset hw) (hq.inside w hr))⟩
  have bound := ((start.initial hpre).extend e (hq.mono sub) dis).bound wt
  rw [List.length_append] at bound
  omega

include h wt hm tr a in
/-- The extended list is exactly the original list, the whole approach
to y, and the extended entrance with its first vertex y omitted. -/
theorem Qualifies.extend_return (R : ReturnData G S J K T y v g b B q (A+p.length) f L)
    (hac : A ≤ C) (he : f + L = 2*d) (small : 2*L+1 ≤ d)
    (hl : Path G S u y l) (len : A + p.length + l.length + B.length ≤ L+2) :
    Qualifies G W α d A C T v (p ++ (l ++ B.tail)) := by
  obtain ⟨hj,eq,meet⟩ := approach_join a hl R.approach
  have dis : List.Disjoint p (l ++ B.tail) := fun w hw hjw => h.avoids w hw (hj.inside w hjw)
  have st := h.start.extend (h.last hm tr) (hj.mono h.sub) dis
  have sub := R.sub.trans a.in_S
  have bridge : ∀ z ∈ p ++ (l ++ B.tail), z ∈ J → z ∈ B := by
    intro z hz hJ
    exact meet z ((List.mem_append.mp hz).resolve_left (fun hp => h.avoids z hp (a.in_S hJ))) hJ
  refine ⟨sub.trans h.sub,R.region,R.target,st,?_,?_,?_,fun hbig => (hbig.not_ge hac).elim⟩
  · exact fun z hz ht => (R.apart z ht).2 (bridge z hz (R.sub ht))
  · intro w hw c hc ew
    rcases h.cover w hw c (sub hc) ew with hs | hp
    · rcases R.parents w hs c hc ew with ht | hb
      · exact .inl ht
      right
      apply List.mem_append_right
      obtain ⟨s,hs⟩ := List.head?_eq_some_iff.mp R.approach.first
      rw [hs] at hb ⊢
      rcases List.mem_cons.mp hb with rfl | hm'
      · exact List.mem_append_left _ hl.end_mem
      exact List.mem_append_right _ hm'
    exact .inr (List.mem_append_left _ hp)
  · have noP : ∀ w ∈ p, w ∉ K := fun w hw hk => h.avoids w hw (a.in_S (R.base hk))
    have noL : ∀ w ∈ l, w ∉ K := fun w hw hk =>
      hl.avoids_region (J := J) (fun h => (mem_erase.mp (a.sub h)).1 rfl)
        a.only w hw (R.base hk)
    have ord : (p ++ (l ++ B.tail)).Pairwise (fun i j => i ∈ K → j ∈ K) := by
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_of_forall_mem_list (fun w hw _ _ hk => (noP w hw hk).elim),
        ?_, fun w hw _ _ hk => (noP w hw hk).elim⟩
      exact List.pairwise_append.mpr
        ⟨List.pairwise_of_forall_mem_list (fun w hw _ _ hk => (noL w hw hk).elim),
          R.ordered.sublist (List.tail_sublist _),fun w hw _ _ hk => (noL w hw hk).elim⟩
    have short : A + (p ++ (l ++ B.tail)).length ≤ L+1 := by
      rw [List.length_append]
      omega
    exact fun _ _ _ => test_extended wt a R he small st (a.in_S.trans h.sub) ord short bridge

include h wt hm tr a in
theorem Qualifies.no_meeting (meet : Meeting G S J K group b g B)
    (hac : A ≤ C) (sub : K ⊆ J) (hb : Entrance G (insert y J) K y b B)
    (hne : group b ≠ group g) (cross : Crossings G K group f)
    (he : f + L = 2*d) (small : 2*L+1 ≤ d) : False := by
  obtain ⟨T,v,w,_,ts,st,hv,hw,eq,step,apart,parents,q,exit,miss,dis⟩ := meet
  obtain ⟨B',hp,len,ord,mem⟩ := hb.cover (sub.trans (subset_insert _ _)) hw step
  have hg := exit.target
  obtain ⟨l,hl⟩ := h.strong u h.target y a.parent
  obtain ⟨t,ht,hlen⟩ := cross.between hb.target hg hne
  have bound := h.entrance_bound wt hm tr a hl sub hb ht hlen he
  have pos := hl.positive
  have group_eq : ∀ i ∈ B', i ∈ K → group i = group b := by
    intro i hi hk
    rcases (mem i).mp hi with hi | rfl
    · exact congrArg group (hb.only i hi hk)
    exact eq
  have R : ReturnData G S J K T y v g w B' q (A+p.length) f L := by
    refine ⟨st,hv,ts,sub,hp,ord,by omega,?_,?_,exit,?_,?_,hw⟩
    · intro i hi
      obtain ⟨hn,ho⟩ := apart i hi
      exact ⟨hn,fun e => ((mem i).mp e).elim ho (fun he' => hn (he'.symm ▸ hw))⟩
    · exact fun i hi z hz e => (parents i hi z hz e).imp_right (mem i).mpr
    · intro i hi
      refine ⟨miss i hi,?_⟩
      intro hip
      have ei := ((mem i).mp hip).resolve_left (dis i hi)
      have eig := exit.only i (.tail _ hi) (ei.symm ▸ hw)
      exact hne (eq.symm.trans (congrArg group (ei.symm.trans eig)))
    · intro i hi hk
      exact cross.between hg hk (fun e => hne ((group_eq i hi hk).symm.trans e.symm))
  have new := h.extend_return wt hm tr a R hac he small hl (by omega)
  exact (card_erase_lt_of_mem h.target).not_ge ((hm new).trans (card_le_card (ts.trans a.sub)))

/-- The interior vertices in J outside the contact set. -/
def interiors (J K : Finset V) (B Q : List V) : Finset V :=
  (J \ K) ∩ (B.toFinset ∪ Q.toFinset)

theorem mem_interiors {M : ℕ} (acc : Access G S J u y d M)
    (hb : Entrance G (insert y J) K y b B) (hq : Entrance G (insert y J) K y g Q) :
    z ∈ interiors J K B Q ↔ (z ∈ B ∧ z ≠ y ∧ z ≠ b) ∨ (z ∈ Q ∧ z ≠ y ∧ z ≠ g) := by
  simp only [interiors,mem_inter,mem_sdiff,mem_union,List.mem_toFinset]
  constructor
  · rintro ⟨⟨hj,hk⟩,hp | hp⟩
    · exact .inl ⟨hp,fun e => acc.outside (e ▸ hj),fun e => hk (e.symm ▸ hb.target)⟩
    exact .inr ⟨hp,fun e => acc.outside (e ▸ hj),fun e => hk (e.symm ▸ hq.target)⟩
  rintro (⟨hp,hn,hne⟩ | ⟨hp,hn,hne⟩)
  · exact ⟨⟨(mem_insert.mp (hb.inside z hp)).resolve_left hn,
      fun hk => hne (hb.only z hp hk)⟩,.inl hp⟩
  exact ⟨⟨(mem_insert.mp (hq.inside z hp)).resolve_left hn,
    fun hk => hne (hq.only z hp hk)⟩,.inr hp⟩

include h wt hm tr a in
/-- Lemma 5 for the actual pair of entrances, with X fixed to their interiors. -/
theorem Qualifies.exterior (hac : A ≤ C) (sub : K ⊆ J)
    (hb : Entrance G (insert y J) K y b B) (hq : Entrance G (insert y J) K y g Q)
    (hne : group b ≠ group g) (dis : ∀ w ∈ B, w ∈ Q → w = y)
    (cross : Crossings G K group f) (he : f + L = 2*d) (small : 2*L+1 ≤ d) :
    (interiors J K B Q).card ≤ 2*L ∧
    ∀ q, Cycle G (J \ (K ∪ interiors J K B Q)) q → q.length ≤ L := by
  constructor
  · obtain ⟨_,hl,hlen⟩ := cross.between hb.target hq.target hne
    obtain ⟨_,hl',hlen'⟩ := cross.between hq.target hb.target hne.symm
    have := a.approach sub hb hl hlen he
    have := a.approach sub hq hl' hlen' he
    have upper : (interiors J K B Q).card ≤ B.length + Q.length :=
      (card_le_card inter_subset_right).trans
        ((card_union_le _ _).trans
          (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
    omega
  intro c hc
  by_contra! hlarge
  obtain ⟨v,w,hpath,e⟩ := hc
  have cap : ∀ x t, Path G (insert y J) y x t → t.length ≤ f + L := by
    intro x t ht
    have := a.bound ht
    omega
  have miss : ∀ i ∈ c, i ∉ K ∧ i ∉ B ∧ i ∉ Q := by
    intro i hi
    obtain ⟨hin,hout⟩ := mem_sdiff.mp (hpath.inside i hi)
    have hK : i ∉ K := fun hmem => hout (mem_union_left _ hmem)
    have hn : i ∉ B.toFinset ∪ Q.toFinset :=
      fun hx => hout (mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hin,hK⟩, hx⟩))
    exact ⟨hK, by simpa using hn⟩
  have cycle : Cycle G J c := ⟨v,w,hpath.mono sdiff_subset,e⟩
  rcases exists_meeting a.outside sub a.strong a.only hb hq hne dis cross cap cycle hlarge miss
    with meeting | meeting
  · exact h.no_meeting wt hm tr a meeting hac sub hb hne cross he small
  exact h.no_meeting wt hm tr a meeting hac sub hq hne.symm cross he small

end Jackson.ExactDescent
