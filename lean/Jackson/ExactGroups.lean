import Jackson.ExactTrim

/-! Proposition 15, existence on a subsequence. Reciprocal integer
tolerances characterize little-o for nonnegative integer errors.
The subsequence uses a single alternative and a fixed linear constant. -/
namespace Jackson
open Finset
universe u

def Grows (d : ℕ → ℕ) : Prop := ∀ n : ℕ, ∃ N, ∀ i ≥ N, n ≤ d i
def Sublinear (d e : ℕ → ℕ) : Prop := ∀ n : ℕ, ∃ N, ∀ i ≥ N, n * e i ≤ d i

namespace Pruning

theorem select_indices {P : ℕ → ℕ → Prop} (pool : ∀ n m, ∃ i ≥ m, P n i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P n (φ n) := by
  choose next le good using pool
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun n prev => next (n+1) (prev+1))
  refine ⟨φ,strictMono_nat_of_lt_succ (fun i => le (i+1) (φ i+1)),?_⟩
  rintro (_|n)
  · exact good 0 0
  exact good (n+1) (φ n+1)

theorem Raw.weaken {V : Type*} [DecidableEq V] {G : V → V → Prop} {S : Finset V}
    {d n m w : ℕ} (h : Raw G S d n w) (le : m ≤ n) : Raw G S d m w := by
  obtain ⟨big,K,H,B,s,k,E,h,small,eq⟩ := h
  exact ⟨le.trans big,K,H,B,s,k,E,h,(Nat.mul_le_mul_right _ le).trans small,eq⟩

variable {V : ℕ → Type u} [∀ i, DecidableEq (V i)]
    {G : ∀ i, V i → V i → Prop} {S : ∀ i, Finset (V i)} {d : ℕ → ℕ}

theorem dichotomy (pool : ∀ n m : ℕ, ∃ i ≥ m, ∃ w, Raw (G i) (S i) (d i) n w) :
    ∃ c : ℕ, ∀ n m : ℕ, ∃ i ≥ m, ∃ w, Raw (G i) (S i) (d i) n w ∧
      (if c = 0 then n*w ≤ d i else d i ≤ c*w) := by
  classical
  by_cases f : ∃ c : ℕ, 0 < c ∧ ∀ n m : ℕ, ∃ i ≥ m, ∃ w,
      Raw (G i) (S i) (d i) n w ∧ d i ≤ c*w
  · obtain ⟨c,hc,p⟩ := f
    exact ⟨c,by simpa only [ite_eq_right (Nat.ne_of_gt hc)] using p⟩
  push Not at f
  refine ⟨0,fun n m => ?_⟩
  obtain ⟨t,j,hj⟩ := f (n+1) (by omega)
  obtain ⟨i,hi,w,r⟩ := pool (t+n) (j+m)
  have := hj i (by omega) w (r.weaken (by omega))
  refine ⟨i,by omega,w,r.weaken (by omega),?_⟩
  rw [ite_eq_left rfl]
  rw [Nat.add_mul,Nat.one_mul] at this
  omega

end Pruning
open Pruning

/-- Proposition 15, existence. The error on the selected terms is
sublinear, with the same bound on every degree test on a given term.
The constant c is common to the entire subsequence. -/
theorem proposition15 {V : ℕ → Type u} [∀ i, DecidableEq (V i)]
    (G : ∀ i, V i → V i → Prop) (S : ∀ i, Finset (V i)) (x : ∀ i, V i)
    (d err : ℕ → ℕ) (large : Grows d) (small : Sublinear d err)
    (hyp : ∃ N, ∀ i ≥ N, Initial (G i) (S i) (x i) (d i) (err i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Grows (d ∘ φ) ∧ ∃ c : ℕ, ∃ E : ℕ → ℕ,
      Sublinear (d ∘ φ) E ∧
      ∀ j, ∃ K ⊆ S (φ j), ∃ H B s, DegreeGroups (G (φ j)) K H B s (d (φ j)) (E j) ∧
        ((c = 0 ∧ H = B) ∨ (0 < c ∧ d (φ j) ≤ 2*c*(H \ B).card)) := by
  obtain ⟨N,h⟩ := hyp
  have pool : ∀ n m : ℕ, ∃ i ≥ m, ∃ w, Raw (G i) (S i) (d i) n w := by
    intro n m
    obtain ⟨D,get⟩ := initial_groups.{u} n
    obtain ⟨b,hb⟩ := large D
    obtain ⟨a,ha⟩ := small (100*(n+1))
    let i := m+N+b+a
    exact ⟨i,by unfold i; omega,get _ (hb i (by unfold i; omega)) _
      (ha i (by unfold i; omega)) (h i (by unfold i; omega))⟩
  obtain ⟨c,p⟩ := dichotomy pool
  have ready : ∀ n m : ℕ, ∃ i ≥ m, Result (G i) (S i) (d i) n c := by
    intro n m
    obtain ⟨t,prune⟩ := trim_accuracy.{u} n c
    obtain ⟨i,ge,w,r,side⟩ := p t m
    exact ⟨i,ge,prune r side⟩
  obtain ⟨φ,inc,terms⟩ := select_indices ready
  unfold Result at terms
  choose E price groups using terms
  refine ⟨φ,inc,?_,c,E,?_,groups⟩
  · intro n
    obtain ⟨b,hb⟩ := large n
    exact ⟨b,fun i hi => hb (φ i) (hi.trans (inc.id_le i))⟩
  intro n
  exact ⟨n,fun i hi => (Nat.mul_le_mul_right _ hi).trans (price i)⟩

end Jackson
