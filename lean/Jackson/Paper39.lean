import Jackson.ExactDescentProof
import Jackson.ExactTarget
import Jackson.ExactLimits

/-! Theorem 1 with the two successive minima of Sections 3 and 2.
The first minimum may change the ambient graph. The second keeps
that graph and its charges fixed and minimizes over actual paths. -/
namespace Jackson
universe u

theorem proposition6 {V : Type u} {G : V → V → Prop} {S : Finset V} {d : ℕ}
    (hd : 10 ≤ d) (host : Host G S d) (cap : ∀ p, Cycle G S p → p.length ≤ 2*d) :
    ∃ (T : Type u) (D : T → T → Prop) (W : Finset T) (r : T) (α : T → ℕ) (A : ℕ),
      Circle.TwoClassMinimum.{u} d W.card ∧ Oriented D ∧ Target D W r α d A := by
  obtain ⟨w,minimal⟩ := Circle.two_class_minimum host.orient host.strong host.nonempty
    (by omega : 0 < d) host.indegree host.outdegree (fun {_} => cap _)
  obtain ⟨T,D,W,r,α,A,eq,ho,ht⟩ := minimal.target (by omega)
  exact ⟨T,D,W,r,α,A,eq.symm ▸ minimal,ho,ht⟩

theorem paper39 : JacksonLarge.{u} := by
  classical
  obtain ⟨b,hb,k₀,find⟩ := (successor_search.{u}.groups complete_groups)
  obtain ⟨C,common,rate⟩ := ExactDescent.uniform_errors
    (successor_search.{u}.rooted exclude_rooted)
  obtain ⟨d₀,small⟩ := rate (b*3) (by omega)
  refine ⟨max 10 (max d₀ (k₀+1)),?_⟩
  intro d hd V G S host
  cases d with
  | zero => omega
  | succ k =>
    by_contra no
    have cap : ∀ p, Cycle G S p → p.length ≤ 2*(k+1) :=
      fun p hp => Nat.le_of_not_gt fun hgt => no ⟨p,hp,hgt⟩
    obtain ⟨T,D,W,r,α,A,_,ho,ht⟩ := proposition6 (by omega) host cap
    exact ExactDescent.impossible ht ((common (k+1)).2 D ho) hb (small (k+1) (by omega))
      (fun J M le => find k (by omega) M le (flip D) J)

end Jackson
