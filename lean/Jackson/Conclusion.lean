import Jackson.SearchUse
import Jackson.Exchange

/-! The contradiction in §2.4 uses precisely the same M on both sides. -/
namespace Jackson
universe u

theorem Window.impossible {V : Type u} [DecidableEq V] {D : V → V → Prop}
    {J U : Finset V} {k M e : ℕ} (w : Window D J k M)
    (ready : ReadyForPacking D J U k M e) (links : LinkSupply D J k e U) : False := by
  obtain ⟨H,B,mate,c,base,cond,join⟩ := links
  obtain ⟨X,_,xe,cycles⟩ := ready.exterior
  obtain ⟨a,b,roots⟩ := w.root_pair
  let N := 2*k+1-M
  have cap := ready.order
  have gap := ready.gap
  have eq : N+M = 2*k+1 := by unfold N; omega
  obtain ⟨p,hp,len⟩ := Packing.finish w.orient w.strong roots ready.long w.pos
    w.degree ready.full ready.sub base eq (by omega) (by omega) ready.cost ready.small
    xe cycles cond join
  have := w.ceiling p hp
  omega

/-- Finite deduction with the uniform errors already chosen. -/
theorem of_estimates (reduce : Reduction.{u}) (rooted : RootedAsymptotic.{u})
    (search : GroupSearch.{u}) : JacksonLarge.{u} := by
  classical
  obtain ⟨b,hb,k₀,find⟩ := search
  obtain ⟨d₀,common⟩ := uniform_rooted rooted (b*3) (by omega)
  refine ⟨max 10 (max d₀ (k₀+1)),?_⟩
  intro d hd V G S host
  cases d with
  | zero => omega
  | succ k =>
    by_contra no
    have cap : ∀ p, Cycle G S p → p.length ≤ 2*(k+1) :=
      fun p hp => Nat.le_of_not_gt fun hgt => no ⟨p,hp,hgt⟩
    obtain ⟨W,r,α,A,ht⟩ := reduce (by omega) host cap
    obtain ⟨C,small,est⟩ := common (k+1) (by omega)
    obtain ⟨J,U,M,e,w,ready,links⟩ := ht.prepare (est G host.orient) hb small
      (fun J M le => find k (by omega) M le (flip G) J)
    exact w.impossible ready links

/-- Logical dependencies are explicit. Each remaining input has to hold
uniformly in the size of the graph. -/
theorem of_search_and_comparisons (reduce : Reduction.{u}) (search : SuccessorSearch.{u})
    (groups : GroupCompletion.{u}) (rooted : ExcludeRootedMinimum.{u}) :
    JacksonLarge.{u} :=
  of_estimates reduce (search.rooted rooted) (search.groups groups)

theorem reduction : Reduction.{u} := by
  intro V G S d hd host cap
  exact Circle.target_of_no_long_cycle host.orient host.strong host.nonempty
    (by omega) host.indegree host.outdegree (fun _ => cap _)

/-- The three outstanding uniform implications in §§4–5, separated
from the proved one-degree reduction and finite packing argument. -/
theorem of_remaining_inputs (search : SuccessorSearch.{u}) (groups : GroupCompletion.{u})
    (rooted : ExcludeRootedMinimum.{u}) : JacksonLarge.{u} :=
  of_search_and_comparisons reduction search groups rooted

end Jackson
