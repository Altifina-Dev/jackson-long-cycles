import Jackson.Successors
import Mathlib.Tactic.Ring
import Jackson.Statement
import Jackson.RootedSearch

/-! Two uses of the same search lemma. The rooted comparison takes
a common error for all smaller degrees. The group search uses the
near-equality case to retain singletons and an actual matching. -/
namespace Jackson
universe u

variable {V : Type u} {D : V → V → Prop} {S : Finset V} {t d n : ℕ}

theorem SuccessorSearch.from_root (search : SuccessorSearch.{u}) (hn : 100 ≤ n) :
    ∃ t₀, ∀ t ≥ t₀, 0 < t → ∀ {V : Type u} (G : V → V → Prop) (S : Finset V),
      Oriented G → Strong G S → (∀ v ∈ S, t ≤ (inNeighbors G S v).card) →
      ∀ x ∈ S, ∃ y p, Path G S x y p ∧ 2*t ≤ p.length + 2*(t/n) := by
  classical
  obtain ⟨t₀,est⟩ := search n hn
  refine ⟨t₀,?_⟩
  intro t ht htpos V G S ho hs hdeg x hx
  have strong : Strong (flip G) S := by
    intro a ha b hb
    obtain ⟨_,hp⟩ := hs b hb a ha
    exact ⟨_,hp.reverse⟩
  have orient : Oriented (flip G) := fun _ _ e => ho e
  by_cases cap : ∀ a p, Path (flip G) S a x p → p.length ≤ 3*t
  · obtain ⟨a,p,s,U,hp,hU,deg⟩ := est t ht htpos (flip G) S x orient strong hx hdeg cap
    have length := hU.twice (d := t) (e := t/n) orient (by
      intro v hv
      have := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
        (by rw [Nat.mul_comm]; exact deg v hv :
          (t - (outNeighbors (flip G) (U.image s) v).card)*n ≤ t)
      omega)
    rw [List.toFinset_card_of_nodup hp.nodup] at length
    exact ⟨a,_,hp.reverse,by simpa using length⟩
  · push Not at cap
    obtain ⟨a,p,hp,hgt⟩ := cap
    exact ⟨a,_,hp.reverse,by rw [List.length_reverse]; omega⟩

/-- This is the remaining contradiction at the auxiliary minimum of §5. -/
def ExcludeRootedMinimum : Prop :=
  ∀ {V : Type u} {d C : ℕ}, 100 ≤ C → Rooted.Uniform V d C →
    ∀ (H : V → V → Prop) T r x t, Rooted.Minimum H T r x t d C → False

theorem SuccessorSearch.rooted (search : SuccessorSearch.{u})
    (exclude : ExcludeRootedMinimum.{u}) : RootedAsymptotic.{u} := by
  intro n hn
  let m := 4*n + 100
  obtain ⟨t₀,est⟩ := search.from_root (n := m) (by unfold m; omega)
  refine ⟨2*(2*t₀ + 140)*n, ?_⟩
  intro d hd hdpos V G S r ho hs size hr floor
  let C := 2*t₀ + 100 + 2*(d/m)
  have hc : 100 ≤ C := by unfold C; omega
  have common : Rooted.Uniform V d C := by
    intro F T t ori strong tp le deg u hu
    by_cases h : t₀ ≤ t
    · obtain ⟨v,p,hp,hlen⟩ := est t h tp F T ori strong deg u hu
      have : t/m ≤ d/m := Nat.div_le_div_right le
      exact ⟨v,p,hp,by unfold C; omega⟩
    · exact ⟨u,_,Path.singleton hu,by unfold C; omega⟩
  have rooted := Rooted.estimate_of_no_minimum ho (exclude hc common)
  obtain ⟨v,p,hp,len⟩ := rooted hs size hr hdpos le_rfl floor
  have hbudget : n * (C + 40) ≤ d := by
    have h₁ := Nat.mul_div_le d m
    have h₂ := Nat.mul_le_mul_right (d/m) (by unfold m; omega : 4*n ≤ m)
    have h₃ : 2*(n*(2*t₀+140)) ≤ d := by
      rw [Nat.mul_comm n, ← Nat.mul_assoc]
      exact hd
    have he : n*(C+40) = n*(2*t₀+140) + 2*n*(d/m) := by
      unfold C
      ring
    rw [he]
    rw [Nat.mul_assoc] at h₂
    rw [Nat.mul_assoc]
    omega
  exact ⟨v,p,hp,(Nat.mul_le_mul_left n (by omega : 2*d - p.length ≤ C+40)).trans hbudget⟩

/-- The remaining part of §4 starts with an actual collection of
disjoint singletons and arcs, with the indicated common degree floor.
The two types of group structure may be chosen at this stage. -/
def GroupCompletion : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ k₀, ∀ k ≥ k₀, ∀ M e : ℕ, r*(e+M) ≤ k →
    ∀ {V : Type u} [DecidableEq V] (D : V → V → Prop) (J : Finset V),
      SearchInput D J k M → ∀ K ⊆ J, ∀ H B s, Packing.Base D K H B s →
      K.card ≤ 2*k → 2*k ≤ K.card + e →
      (∀ a ∈ K \ B, k ≤ (outNeighbors D H a).card + e) → HasGroups D J k M

theorem SuccessorSearch.groups (search : SuccessorSearch.{u})
    (finish : GroupCompletion.{u}) : GroupSearch.{u} := by
  obtain ⟨r, hr, k₀, complete⟩ := finish
  let n := 100 + 16*r
  have hn : 100 ≤ n := by unfold n; omega
  obtain ⟨d₀, est⟩ := search n hn
  refine ⟨n,by omega,max (max (2*d₀) k₀) n,?_⟩
  intro k hk M hsmall V dec D J input
  obtain ⟨x,hx,short⟩ := input.short
  let d := k + 1 - M
  have hpos := input.pos
  have hnM : 3*M ≤ k := (Nat.mul_le_mul_right M (by omega : 3 ≤ n)).trans hsmall
  have hd : d₀ ≤ d := by unfold d; omega
  have hdk : d ≤ k := by unfold d; omega
  have cap : ∀ a p, Path D J a x p → p.length ≤ 3*d := by
    intro a p hp
    have := short a p hp
    unfold d
    omega
  obtain ⟨a,p,s,U,hp,hU,deg⟩ := est d hd (by unfold d; omega) D J x
    input.orient input.strong hx (fun z hz => by
      have := input.degree z hz
      unfold d
      omega) cap
  let E := M + d/n
  have row : ∀ v ∈ U, k ≤ (outNeighbors D (U.image s) v).card + E := by
    intro v hv
    have hgap : d - (outNeighbors D (U.image s) v).card ≤ d/n :=
      (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by rw [Nat.mul_comm]; exact deg v hv)
    have hd' : d + M = k+1 := by unfold d; omega
    unfold E
    omega
  have hcap : p.toFinset.card ≤ 2*k := by
    rw [List.toFinset_card_of_nodup hp.nodup]
    have := short a p hp
    omega
  obtain ⟨K,ks,H,B,base,size,floor⟩ := hU.pairs input.orient row hcap
  have sub : K ⊆ J := fun v hv => hp.inside v (List.mem_toFinset.mp (ks hv))
  have small : r*(6*E + 2 + M) ≤ k := by
    have h₁ := (Nat.mul_le_mul_right M (show 16*r ≤ n by unfold n; omega)).trans hsmall
    have h₂ := (Nat.mul_le_mul_right (d/n) (show 16*r ≤ n by unfold n; omega)).trans
      ((Nat.mul_div_le d n).trans hdk)
    rw [Nat.mul_assoc] at h₁ h₂
    have he : r*(6*E+2+M) = 7*(r*M) + 6*(r*(d/n)) + 2*r := by
      unfold E
      ring
    rw [he]
    unfold n at hk
    omega
  exact complete k (by omega) M _ small D J input K sub H B s base
    ((Finset.card_le_card ks).trans hcap) size (fun v hv => by have := floor v hv; omega)

end Jackson
