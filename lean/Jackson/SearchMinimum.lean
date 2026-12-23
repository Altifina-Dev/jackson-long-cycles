import Jackson.Omission
import Jackson.SearchExit
import Jackson.SearchNumbers
import Jackson.Continue

/-! A minimum strong set with an entering and a leaving path.
Only the prefix p before r is stored. The exit l includes both ends. -/
namespace Jackson.Search
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {D H J K : Finset V} {x r y a s w : V} {p l f j : List V}
    {n b k e t q d L m : ℕ}

structure Trial (G : V → V → Prop) (D H : Finset V) (x : V)
    (k t L : ℕ) (J : Finset V) (y r s : V) (p l : List V) : Prop where
  sub : J ⊆ H
  strong : Strong G J
  entry : Entrance G H J y r (p ++ [r])
  start : s ∈ J
  exit : Path G D s x l
  only : ∀ v ∈ l, v ∈ J → v = s
  cap : (p ++ [r]).length ≤ 3*k
  budget : ∀ v ∈ J, L*(charged G H J p t v).card ≤ 3*k+p.length+l.length

def Least (G : V → V → Prop) (D H : Finset V) (x : V) (k t L : ℕ) (J : Finset V) : Prop :=
  ∀ ⦃K y r s p l⦄, Trial G D H x k t L K y r s p l → J.card ≤ K.card

omit [DecidableEq V] in
theorem sink_set (G : V → V → Prop) (ne : H.Nonempty) :
    ∃ J, J.Nonempty ∧ J ⊆ H ∧ Strong G J ∧ ∀ w ∈ H, ∀ v ∈ J, G v w → w ∈ J := by
  obtain ⟨J,hj,sub,hs,out⟩ := exists_source (flip G) ne
  refine ⟨J,hj,sub,?_,out⟩
  intro u hu v hv
  obtain ⟨_,hp⟩ := hs v hv u hu
  exact ⟨_,hp.reverse⟩

theorem minimize (setup : ExitSetup G D H x k q (3*k)) (hq : q < k) (t L : ℕ) :
    ∃ J y r s p l, Trial G D H x k t L J y r s p l ∧ Least G D H x k t L J := by
  classical
  obtain ⟨J,ne,sub,hs,out⟩ := sink_set G setup.nonempty
  have zero : ∀ v ∈ J, outNeighbors G (H \ J) v = ∅ := by
    intro v hv
    apply eq_empty_of_forall_notMem
    intro u hu
    obtain ⟨h,e⟩ := mem_outNeighbors.mp hu
    exact (mem_sdiff.mp h).2 (out _ (mem_sdiff.mp h).1 v hv e)
  obtain ⟨s,hj,l,hl,off⟩ := setup.first sub ne hs (by
    intro v hv
    rw [zero v hv,card_empty]
    omega)
  have init : Trial G D H x k t L J s s s [] (s::l) := by
    refine ⟨sub,hs,⟨Path.singleton (sub hj),hj,fun v hv _ => List.mem_singleton.mp hv⟩,hj,hl,
      fun v hv h => (List.mem_cons.mp hv).resolve_right (fun hm => off v hm h),
      by simp; omega,?_⟩
    intro v hv
    simp [charged,zero v hv]
  have hex : ∃ c : ℕ, ∃ J y r s p l, Trial G D H x k t L J y r s p l ∧ J.card = c :=
    ⟨_,_,_,_,_,_,_,init,rfl⟩
  obtain ⟨J,y,r,s,p,l,h,he⟩ := Nat.find_spec hex
  refine ⟨J,y,r,s,p,l,h,?_⟩
  intro K a v w f j ht
  rw [he]
  exact Nat.find_min' hex ⟨K,a,v,w,f,j,ht,rfl⟩

namespace Trial

theorem cost (h : Trial G D H x k t L J y r s p l) (num : Numbers n b k e t q d L m)
    (cap : ∀ a z, Path G D a x z → z.length ≤ 3*k) :
    ∀ v ∈ J, (charged G H J p t v).card ≤ t := by
  intro v hv
  have := h.cap
  have := cap _ _ h.exit
  have := h.budget v hv
  apply num.bound
  simp only [List.length_append,List.length_singleton] at *
  omega

theorem degree (h : Trial G D H x k t L J y r s p l) (num : Numbers n b k e t q d L m)
    (setup : ExitSetup G D H x k q (3*k)) (cap : ∀ a z, Path G D a x z → z.length ≤ 3*k) :
    ∀ v ∈ J, q ≤ (outNeighbors G J v).card + 2*t := by
  intro v hv
  have sub : outNeighbors G H v ⊆ outNeighbors G J v ∪ outNeighbors G (H \ J) v := by
    intro w hw
    obtain ⟨hw,ed⟩ := mem_outNeighbors.mp hw
    by_cases hj : w ∈ J
    · exact mem_union_left _ (mem_outNeighbors.mpr ⟨hj,ed⟩)
    exact mem_union_right _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨hw,hj⟩,ed⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := setup.degree v (h.sub hv)
  have := lost h.entry h.strong hv t
  have := h.cost num cap v hv
  omega

theorem smaller (h : Trial G D H x k t L J y r s p l)
    (least : Least G D H x k t L J) (num : Numbers n b k e t q d L m)
    (setup : ExitSetup G D H x k q (3*k)) (cap : ∀ a z, Path G D a x z → z.length ≤ 3*k)
    (sub : K ⊆ J) (off : r ∉ K) (strong : Strong G K)
    (entry : Entrance G J K r a (f ++ [a])) (start : w ∈ K) (exit : Path G D w x j)
    (only : ∀ v ∈ j, v ∈ K → v = w)
    (δ : ℕ) (small : δ ≤ 6*t) (gain : L*δ+l.length ≤ f.length+j.length)
    (growth : ∀ v ∈ K, (charged G H K (p ++ f) t v).card ≤
      (charged G H J p t v).card + δ) : False := by
  have strict : K ⊂ J := ⟨sub,fun rev => off (rev h.entry.target)⟩
  have enter := advance h.entry h.sub sub entry
  have bound : ∀ v ∈ K, (outNeighbors G (H \ K) v).card + q ≤ k := by
    intro v hv
    have := lost enter strong hv t
    have := growth v hv
    have := h.cost num cap v (sub hv)
    have := num.floor
    omega
  apply (card_lt_card strict).not_ge
  apply least (K := K) (y := y) (r := a) (s := w) (p := p ++ f) (l := j)
  refine ⟨sub.trans h.sub,strong,enter,start,exit,only,setup.bound (sub.trans h.sub) strong bound enter,?_⟩
  intro v hv
  have mul := Nat.mul_le_mul_left L (growth v hv)
  rw [Nat.mul_add] at mul
  have := h.budget v (sub hv)
  rw [List.length_append]
  omega

theorem cycle (h : Trial G D H x k t L J y r s p l)
    (least : Least G D H x k t L J) (num : Numbers n b k e t q d L m)
    (setup : ExitSetup G D H x k q (3*k)) (cap : ∀ a z, Path G D a x z → z.length ≤ 3*k) :
    Through G J r t := by
  by_contra no
  have ne : (J.erase r).Nonempty := by
    have := h.degree num setup cap r h.entry.target
    have := num.positive
    have := num.large
    have := num.scale
    have := card_le_card (show outNeighbors G J r ⊆ J from
      fun _ hm => (mem_outNeighbors.mp hm).1)
    have := card_erase_of_mem h.entry.target
    exact card_pos.mp (by omega)
  obtain ⟨K,nonempty,sub,hs,sink⟩ := sink_set G ne
  have kj := sub.trans (erase_subset _ _)
  have off : r ∉ K := fun hr => notMem_erase _ _ (sub hr)
  obtain ⟨w,hw,j,hj,len,only⟩ := lengthen_exit (h.sub.trans setup.sub) h.strong h.start
    h.exit h.only kj nonempty
  obtain ⟨_,path⟩ := h.strong r h.entry.target w (kj hw)
  obtain ⟨a,z,hz⟩ := path.enter hw
  obtain ⟨f,rfl⟩ := List.getLast?_eq_some_iff.mp hz.last
  apply h.smaller least num setup cap kj off hs hz hw hj only 0 (by omega) (by simp; omega)
  intro v hv
  exact card_le_card (no_growth sub hz no sink hv)

end Trial
end Jackson.Search
