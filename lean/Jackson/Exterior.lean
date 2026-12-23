import Jackson.Shrink
import Jackson.Meeting

/-! The two entrances account for all long exterior cycles. -/
namespace Jackson
variable {V ι : Type*} {G : V → V → Prop} {W S J K : Finset V}
  {α cost : V → ℕ} {u y g b w : V} {d A C M f L : ℕ} {B : List V} {group : V → ι}

theorem Crossings.between (cross : Crossings G K group f)
    (hb : b ∈ K) (hg : g ∈ K) (hne : group b ≠ group g) :
    ∃ p, Path G K b g p ∧ f ≤ p.length := by
  obtain ⟨w,_,he,_,paths⟩ := cross b hb
  exact paths g hg (fun e => hne (congrArg group e.symm))
    (fun e => hne (he.symm.trans (congrArg group e.symm)))

theorem Entrance.ordered (hb : Entrance G S K y b B) :
    B.Pairwise (fun i j => i ∈ K → j ∈ K) := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hb.last
  have early : ∀ i ∈ p, i ∉ K := hb.early
  apply List.pairwise_append.mpr
  refine ⟨?_, by simp, fun i hi _ _ hk => False.elim (early i hi hk)⟩
  exact (List.pairwise_of_forall_mem_list (fun i hi _ _ hk => False.elim (early i hi hk)))

/-- Append the exceptional member of the pair exactly when needed. -/
theorem Entrance.cover (hb : Entrance G S K y b B) (sub : K ⊆ S)
    (hw : w ∈ K) (step : w = b ∨ G b w) :
    ∃ p, Path G S y w p ∧ p.length ≤ B.length + 1 ∧
      p.Pairwise (fun i j => i ∈ K → j ∈ K) ∧ (∀ i, i ∈ p ↔ i ∈ B ∨ i = w) := by
  by_cases he : w = b
  · subst w
    refine ⟨B,hb.toPath,by omega,hb.ordered,fun i => ?_⟩
    exact ⟨Or.inl,fun h => h.elim id (fun e => e.symm ▸ hb.end_mem)⟩
  have fresh : w ∉ B := fun hm => he (hb.only w hm hw)
  refine ⟨_,hb.toPath.snoc (sub hw) (step.resolve_left he) fresh,by simp,?_,by simp⟩
  exact List.pairwise_append.mpr ⟨hb.ordered,by simp,fun _ _ i hi _ =>
    (List.mem_singleton.mp hi).symm ▸ hw⟩

variable [DecidableEq V]

theorem Meeting.impossible (meet : Meeting G S J K group b g B)
    (a : Access G S J u y d (cost u)) (h : Region G W α d A C S u cost)
    (hm : Minimal G W α d A C S) (hac : A ≤ C)
    (sub : K ⊆ J) (hb : Entrance G (insert y J) K y b B)
    (hne : group b ≠ group g) (cross : Crossings G K group f)
    (he : f + L = 2*d) (small : 2*L + 1 ≤ d) : False := by
  obtain ⟨T,v,w,_,ts,st,hv,hw,eq,step,apart,parents,q,exit,miss,dis⟩ := meet
  obtain ⟨p,hp,len,ord,mem⟩ := hb.cover (sub.trans (Finset.subset_insert _ _)) hw step
  have hg := exit.target
  obtain ⟨_,hl,hlen⟩ := cross.between hb.target hg hne
  have bound := a.approach sub hb hl hlen he
  have group_eq : ∀ i ∈ p, i ∈ K → group i = group b := by
    intro i hi hk
    rcases (mem i).mp hi with hi | rfl
    · exact congrArg group (hb.only i hi hk)
    · exact eq
  have R : ReturnData G S J K T y v g w p q (cost u) f L := by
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
  exact R.impossible a h hm hac he small

/-- Lemma de:exterior, including the quantitative size of the exceptional set. -/
theorem Access.exterior (a : Access G S J u y d (cost u))
    (h : Region G W α d A C S u cost) (hm : Minimal G W α d A C S) (hac : A ≤ C)
    (sub : K ⊆ J) (entrances : TwoEntrances G (insert y J) K y group)
    (cross : Crossings G K group f) (he : f + L = 2*d) (small : 2*L + 1 ≤ d) :
    ∃ X ⊆ J \ K, X.card ≤ 2*L ∧ ∀ q, Cycle G (J \ (K ∪ X)) q → q.length ≤ L := by
  obtain ⟨b,g,B,Q,hb,hq,hne,dis⟩ := entrances
  let X := (J \ K) ∩ (B.toFinset ∪ Q.toFinset)
  have size : X.card ≤ 2*L := by
    obtain ⟨_,hl,hlen⟩ := cross.between hb.target hq.target hne
    obtain ⟨_,hl',hlen'⟩ := cross.between hq.target hb.target hne.symm
    have := a.approach sub hb hl hlen he
    have := a.approach sub hq hl' hlen' he
    have upper : X.card ≤ B.length + Q.length :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_union_le _ _).trans
          (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))
    omega
  refine ⟨X,Finset.inter_subset_left,size,?_⟩
  intro q hc
  by_contra! hlarge
  obtain ⟨v,w,hpath,e⟩ := hc
  have cap : ∀ x p, Path G (insert y J) y x p → p.length ≤ f + L := by
    intro x p hp
    have := a.bound hp
    omega
  have miss : ∀ i ∈ q, i ∉ K ∧ i ∉ B ∧ i ∉ Q := by
    intro i hi
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp (hpath.inside i hi)
    have hK : i ∉ K := fun hmem => hout (Finset.mem_union_left _ hmem)
    have hn : i ∉ B.toFinset ∪ Q.toFinset :=
      fun hx => hout (Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hin,hK⟩, hx⟩))
    exact ⟨hK, by simpa using hn⟩
  have cycle : Cycle G J q := ⟨v,w,hpath.mono Finset.sdiff_subset,e⟩
  rcases exists_meeting a.outside sub a.strong a.only hb hq hne dis cross cap cycle hlarge miss
    with meeting | meeting
  · exact meeting.impossible a h hm hac sub hb hne cross he small
  · exact meeting.impossible a h hm hac sub hq hne.symm cross he small

end Jackson
