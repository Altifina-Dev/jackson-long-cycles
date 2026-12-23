import Jackson.ExactPaths
import Jackson.Search
import Mathlib.Tactic.Ring

/-! Initial groups in the proof of Proposition 15. The outdegree and
path-order errors may be absorbed into the same integer allowance.
The search runs at d-e while the upper order estimate uses d+e. -/
namespace Jackson.Pruning
open Finset
universe u

variable {V : Type u} [DecidableEq V] {G : V → V → Prop}
    {S H B K : Finset V} {s : V → V} {k d e : ℕ}

structure Initial (G : V → V → Prop) (S : Finset V) (x : V)
    (d e : ℕ) : Prop where
  orient : Oriented G
  strong : Strong G S
  root : x ∈ S
  out : ∀ a ∈ S, d ≤ (outNeighbors G S a).card + e
  paths : ∀ a p, Path G S a x p → p.length ≤ 2*d + e

structure Untrimmed (G : V → V → Prop) (S K H B : Finset V) (s : V → V)
    (d k e : ℕ) : Prop where
  orient : Oriented G
  sub : K ⊆ S
  base : Packing.Base G K H B s
  low : d ≤ k
  high : k ≤ d+e
  cap : K.card ≤ 2*k
  size : 2*k ≤ K.card + e
  floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e

def Raw (G : V → V → Prop) (S : Finset V) (d n w : ℕ) : Prop :=
  n ≤ d ∧ ∃ K H B s k E, Untrimmed G S K H B s d k E ∧
    n*E ≤ d ∧ (H \ B).card = w

theorem initial_groups (m : ℕ) :
    ∃ D, ∀ d ≥ D, ∀ e : ℕ, (100*(m+1))*e ≤ d →
      ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop} {S : Finset V} {x : V},
        Initial G S x d e → ∃ w, Raw G S d m w := by
  let n := 100*(m+1)
  have hn : 100 ≤ n := by unfold n; omega
  obtain ⟨d₀,find⟩ := successor_search.{u} n hn
  refine ⟨2*d₀+n,?_⟩
  intro d hd e he V dec G S x h
  have he' := (Nat.mul_le_mul_right e hn).trans he
  obtain ⟨a,p,s,U,hp,hu,floor⟩ := find (d-e) (by omega) (by omega) G S x h.orient h.strong
    h.root (fun a ha => by have := h.out a ha; omega)
    (fun a p hp => by have := h.paths a p hp; omega)
  let q := (d-e)/n
  have deg : ∀ v ∈ U, d+e ≤ (outNeighbors G (U.image s) v).card + (2*e+q) := by
    intro v hv
    have le : d-e-(outNeighbors G (U.image s) v).card ≤ q :=
      (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr (by rw [Nat.mul_comm]; exact floor v hv)
    omega
  have cap : p.toFinset.card ≤ 2*(d+e) := by
    rw [List.toFinset_card_of_nodup hp.nodup]
    have := h.paths _ _ hp
    omega
  obtain ⟨K,sub,H,B,base,size,out⟩ := hu.pairs h.orient deg cap
  have ks : K ⊆ S := fun v hv => hp.inside v (List.mem_toFinset.mp (sub hv))
  have hq := Nat.zero_le q
  refine ⟨_,by unfold n at hd; omega,K,H,B,s,d+e,6*(2*e+q)+2,
    ⟨h.orient,ks,base,by omega,by omega,(card_le_card sub).trans cap,
     by omega,fun a ha => by have := out a ha; omega⟩,?_,rfl⟩
  have hb : n*q ≤ d-e := Nat.mul_div_le _ _
  have mx : 100*m ≤ n := by unfold n; omega
  have me := (Nat.mul_le_mul_right e mx).trans he
  have mq := (Nat.mul_le_mul_right q mx).trans hb
  rw [Nat.mul_assoc] at me mq
  rw [show m*(6*(2*e+q)+2) = 12*(m*e)+6*(m*q)+2*m by ring]
  omega

theorem Stable.exactGroups (st : Stable G K H B s k e)
    (lo : d ≤ k) (hi : k ≤ d+e) : DegreeGroups G K H B s d (2*e) := by
  obtain ⟨l,h⟩ := label_exists st.base
  have eq : K = kept H B ∅ s := by ext; rw [h.mem]; simp
  have g : GroupProfile G K H B s k e := by simpa [← eq] using st.profile ∅ (by simp)
  exact g.degreeGroups lo hi

end Jackson.Pruning
