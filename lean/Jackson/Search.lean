import Jackson.SearchMinimum
import Jackson.SearchDepart

/-! The two possible choices of exit after one departure. -/
namespace Jackson.Search
open Finset
universe u
variable {V : Type u} [DecidableEq V] {G : V → V → Prop}
    {D H J K R : Finset V} {x r y a s w : V} {p l f z : List V}
    {n b k e t q d L m h u : ℕ}

theorem growth (entry : Entrance G J K r a (f ++ [a])) (sub : K ⊆ J)
    (δ : ℕ) (bound : ∀ v ∈ K, (outNeighbors G (J \ K) v).card ≤ δ) :
    ∀ v ∈ K, (charged G H K (p ++ f) t v).card ≤ (charged G H J p t v).card + δ := by
  intro v hv
  have hm : ∀ w ∈ f, w ∈ J := fun _ hw => entry.inside _ (List.mem_append_left _ hw)
  exact (card_le_card (charge_growth sub hm)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (bound v hv) _))

theorem Trial.impossible (tr : Trial G D H x k t L J y r s p l)
    (least : Least G D H x k t L J) (num : Numbers n b k e t q d L m)
    (setup : ExitSetup G D H x k q (3*k)) (cap : ∀ a z, Path G D a x z → z.length ≤ 3*k)
    (cont : Continuation G D J r x l k t m w z R)
    (dep : DepartureResult G J R r z K h u e)
    (cost : h+1+2*e+R.card ≤ 6*t) (early : u < h) (late : z.length < m*(u+1))
    (small : L*(R.card+2*e+u+1) ≤ h) (large : L*(R.card+2*e+h+1)+h ≤ z.length) :
    False := by
  have off : r ∉ K := fun hr => dep.offZ r hr cont.path.start_mem
  obtain ⟨a,ent,he,size⟩ := dep.enter
  obtain ⟨f,rfl⟩ := List.getLast?_eq_some_iff.mp he.last
  rw [List.length_append,List.length_singleton] at size
  have jd := tr.sub.trans setup.sub
  rcases dep.cases with loss | ⟨i,ui,ih,hi,v,hv,ed⟩
  · obtain ⟨b,hb,j,hj,len,only⟩ := lengthen_exit jd tr.strong tr.start tr.exit tr.only
      dep.sub dep.nonempty
    exact tr.smaller least num setup cap dep.sub off dep.strong he hb hj only
      (R.card+2*e+u+1) (by omega) (by omega) (growth he dep.sub _ loss)
  have after : z.length < m*i := late.trans_le (Nat.mul_le_mul_left m ui)
  obtain ⟨j,hj,len,only⟩ := cont.leave jd dep.sub (fun v hm => ⟨dep.offZ v hm,dep.offR v hm⟩)
    hv hi after ed
  exact tr.smaller least num setup cap dep.sub off dep.strong he hv hj only
    (R.card+2*e+h+1) (by omega) (by omega) (growth he dep.sub _ dep.loss)

end Jackson.Search

namespace Jackson
open Search
universe u

/-- Lemma gr:search, with the error bounded by one nth of k. -/
theorem successor_search : SuccessorSearch.{u} := by
  intro n hn
  obtain ⟨b,hb,chooseSize⟩ := numbers n hn
  obtain ⟨e₀,leave⟩ := Search.depart.{u} b hb
  obtain ⟨k₀,parameters⟩ := chooseSize e₀
  refine ⟨k₀,?_⟩
  intro k hk _ V dec G D x ho hs hx deg cap
  obtain ⟨e,he,t,q,d,L,m,num⟩ := parameters k hk
  by_contra fail
  have no : ∀ a z s U, Path G D a x z → Successors G z.toFinset x s U →
      (∀ v ∈ U, d ≤ (outNeighbors G (U.image s) v).card) → False := by
    intro a z s U path succ row
    exact fail ⟨a,z,s,U,path,succ,fun v hv =>
      (Nat.mul_le_mul_left n (Nat.sub_le_sub_left (row v hv) k)).trans num.goal⟩
  obtain ⟨H,setup⟩ := exit_setup hs hx ho deg cap num.exit
  obtain ⟨J,y,r,s,p,l,tr,least⟩ := minimize setup num.exit t L
  have cycle := tr.cycle least num setup cap
  obtain ⟨w,z,R,cont⟩ := continuation hs cap (tr.sub.trans setup.sub) tr.strong tr.entry.target
    tr.start tr.exit tr.only cycle num.scale num.large
  obtain ⟨h,u,hh,sz,cost,early,late,small,large⟩ :=
    num.est _ cont.lower cont.upper _ cont.small
  have after : z.length < m*h := late.trans_le (Nat.mul_le_mul_left m early)
  obtain ⟨z',path,pre,_⟩ := cont.follow h (by omega) after
  have floor : ∀ v ∈ J, d+(h+1)+2*e+R.card ≤ (outNeighbors G J v).card := by
    intro v hv
    have := tr.degree num setup cap v hv
    have := num.rich
    omega
  obtain ⟨K,dep⟩ := leave e he d h u cont.path cont.longest hh sz floor ⟨_,z',path,pre⟩ no
  exact tr.impossible least num setup cap cont dep cost early late small large

end Jackson
