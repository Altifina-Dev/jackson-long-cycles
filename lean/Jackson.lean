import Jackson.Conclusion
import Jackson.CompleteGroups
import Jackson.Search
import Jackson.RootedFinish
import Mathlib.Data.Fintype.Basic

/-!
# Jackson's bound for all sufficiently large degrees

The threshold is uniform over all finite hosts in the given universe.
The second formulation expands the graph, degree, path and cycle conventions
and uses the whole of a finite vertex type.
-/
namespace Jackson
universe u

/-- Theorem 1 of the 17 December manuscript. -/
theorem jackson_large : JacksonLarge.{u} :=
  of_remaining_inputs successor_search complete_groups exclude_rooted

/-- The finite-type version with all graph hypotheses explicit. -/
theorem jackson_finite :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : V → V → Prop) [DecidableRel G],
      (∀ a b, G a b → ¬G b a) →
      (∀ a b, ∃ p : List V, p.Nodup ∧ p.IsChain G ∧
        p.head? = some a ∧ p.getLast? = some b) →
      (∀ v, d ≤ (Finset.univ.filter (fun u => G u v)).card) →
      (∀ v, d ≤ (Finset.univ.filter (G v)).card) →
      ∃ (p : List V) (a b : V), p.Nodup ∧ p.IsChain G ∧
        p.head? = some a ∧ p.getLast? = some b ∧ G b a ∧ 2*d+1 ≤ p.length := by
  obtain ⟨d₀,main⟩ := jackson_large.{u}
  refine ⟨d₀,?_⟩
  intro d hd V fin ne G dec orient strong din dout
  have host : Host G Finset.univ d := by
    refine ⟨fun a b => orient a b,Finset.univ_nonempty,?_,?_,?_⟩
    · intro a _ b _
      obtain ⟨p,hp,chain,start,stop⟩ := strong a b
      exact ⟨p,hp,chain,fun _ _ => Finset.mem_univ _,start,stop⟩
    · intro v _
      have eq : inNeighbors G Finset.univ v = Finset.univ.filter (fun u => G u v) := by
        ext; simp
      rw [eq]
      exact din v
    intro v _
    have eq : outNeighbors G Finset.univ v = Finset.univ.filter (G v) := by ext; simp
    rw [eq]
    exact dout v
  obtain ⟨p,⟨a,b,path,edge⟩,len⟩ := main d hd G Finset.univ host
  exact ⟨p,a,b,path.nodup,path.chain,path.first,path.last,edge,len⟩

end Jackson
