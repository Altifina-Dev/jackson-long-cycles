import Jackson.Groups
import Jackson.Finish

/-! The exact quantifiers of the manuscript and the finite hypotheses
used to pass from the estimates to the sharp conclusion. -/

namespace Jackson
universe u

/-- Order counts vertices. The ambient type need not be finite, since
all paths and all degree tests are restricted to the finite set S. -/
structure Host {V : Type*} (G : V → V → Prop) (S : Finset V) (d : ℕ) : Prop where
  orient : Oriented G
  nonempty : S.Nonempty
  strong : Strong G S
  indegree : ∀ x ∈ S, d ≤ (inNeighbors G S x).card
  outdegree : ∀ x ∈ S, d ≤ (outNeighbors G S x).card

def LongCycle {V : Type*} (G : V → V → Prop) (S : Finset V) (d : ℕ) : Prop :=
  ∃ p, Cycle G S p ∧ 2*d + 1 ≤ p.length

def JacksonLarge : Prop :=
  ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ {V : Type u} (G : V → V → Prop) (S : Finset V),
    Host G S d → LongCycle G S d

/-- Proposition 6 can work in the same ambient vertex type. -/
def Reduction : Prop :=
  ∀ {V : Type u} {G : V → V → Prop} {S : Finset V} {d : ℕ}, 10 ≤ d →
    Host G S d → (∀ p, Cycle G S p → p.length ≤ 2*d) →
    ∃ W r α A, Target G W r α d A

/-- Lemma 16 at a single sufficiently large parameter. The integer n
is the reciprocal of the allowed relative error. -/
def RootedAsymptotic : Prop :=
  ∀ n : ℕ, 0 < n → ∃ t₀ : ℕ, ∀ t ≥ t₀, 0 < t →
    ∀ {V : Type u} (G : V → V → Prop) (S : Finset V) (r : V),
      Oriented G → Strong G S → 2 ≤ S.card → r ∈ S →
      (∀ ⦃x p⦄, x ≠ r → Path G S x r p → min t p.length ≤ (inNeighbors G S x).card) →
      ∃ y p, Path G S r y p ∧ n * (2*t - p.length) ≤ t

/-- A common error valid for all parameters up to d. In the fixed initial
range a singleton suffices once the common budget absorbs twice the cutoff. -/
theorem uniform_rooted (h : RootedAsymptotic.{u}) (n : ℕ) (hn : 0 < n) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ C : ℕ, n*C ≤ d ∧
      ∀ {V : Type u} (G : V → V → Prop), Oriented G → RootedEstimate G d C := by
  obtain ⟨t₀, est⟩ := h n hn
  refine ⟨2*t₀*n, ?_⟩
  intro d hd
  refine ⟨d/n, Nat.mul_div_le d n, ?_⟩
  intro V G ho S r t hs hsize hr ht htd hdeg
  by_cases hlarge : t₀ ≤ t
  · obtain ⟨y,p,hp,hbudget⟩ := est t hlarge ht G S r ho hs hsize hr hdeg
    have le : 2*t - p.length ≤ d/n :=
      (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; exact hbudget.trans htd)
    exact ⟨y,p,hp,by omega⟩
  · have le := (Nat.le_div_iff_mul_le hn).mpr hd
    exact ⟨r,[r],Path.singleton hr,by omega⟩

/-- Only the minimum degree, a prescribed end and an error bound are
provided to the search. No group, path packing or spanning cycle is given. -/
structure SearchInput {V : Type*} (D : V → V → Prop) (J : Finset V) (k M : ℕ) : Prop where
  orient : Oriented D
  strong : Strong D J
  pos : 0 < M
  degree : ∀ x ∈ J, k+1 ≤ (outNeighbors D J x).card + M
  short : ∃ t ∈ J, ∀ x p, Path D J x t p → M + p.length ≤ 2*k

def LinkSupply {V : Type*} [DecidableEq V] (D : V → V → Prop) (J : Finset V)
    (k e : ℕ) (U : Finset V) : Prop :=
  ∃ H B mate c, Packing.Base D U H B mate ∧ Packing.FinishDegrees D U H B k c e ∧
    Packing.Join D J U H B c e

def HasGroups {V : Type*} [DecidableEq V] (D : V → V → Prop) (J : Finset V)
    (k M : ℕ) : Prop :=
  ∃ e K label, 100*e < k ∧ M ≤ e ∧ Groups D J K label k e (LinkSupply D J k e)

/-- Finite consequence of the search and joining statements in §4. -/
def GroupSearch : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ M : ℕ, b*M ≤ k →
    ∀ {V : Type u} [DecidableEq V] (D : V → V → Prop) (J : Finset V),
      SearchInput D J k M → HasGroups D J k M

/-- A sequence of search instances may have different vertex types.
The uniform threshold follows as soon as the asymptotic argument finds
one good term in every such sequence. -/
structure Instance where
  V : Type u
  dec : DecidableEq V
  D : V → V → Prop
  J : Finset V
  k : ℕ
  M : ℕ
  input : SearchInput D J k M

def Instance.good (I : Instance) : Prop :=
  @HasGroups I.V I.dec I.D I.J I.k I.M

def SearchOnSequences : Prop :=
  ∀ s : ℕ → Instance.{u}, (∀ t : ℕ, ∃ N, ∀ i ≥ N, t ≤ (s i).k) →
    (∀ n : ℕ, ∃ N, ∀ i ≥ N, n * (s i).M ≤ (s i).k) → ∃ i, (s i).good

theorem uniform_search (h : SearchOnSequences.{u}) : GroupSearch.{u} := by
  classical
  by_contra hn
  have bad : ∀ i : ℕ, ∃ I : Instance.{u}, i ≤ I.k ∧ (i+1)*I.M ≤ I.k ∧ ¬ I.good := by
    intro i
    by_contra he
    apply hn
    refine ⟨i+1, Nat.succ_pos _, i, ?_⟩
    intro k hk M hm V dec D J input
    by_contra hno
    exact he ⟨⟨V,dec,D,J,k,M,input⟩,hk,hm,hno⟩
  choose s hs using bad
  obtain ⟨i,hi⟩ := h s (fun t => ⟨t, fun i hti => hti.trans (hs i).1⟩)
    (fun n => ⟨n, fun i hni => (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hni)).trans
      (hs i).2.1⟩)
  exact (hs i).2.2 hi

/-- All the choices in §2 can be made from one target graph and one
common error bound, with M equal to the cost at the unique maximum. -/
theorem Target.prepare {V : Type u} [DecidableEq V] {G : V → V → Prop} {W : Finset V}
    {r : V} {α : V → ℕ} {k A b C : ℕ} (ht : Target G W r α (k+1) A)
    (est : RootedEstimate G (k+1) C) (hb : 0 < b) (small : (b*3)*C ≤ k+1)
    (search : ∀ J, ∀ M : ℕ, b*M ≤ k → SearchInput (flip G) J k M →
      HasGroups (flip G) J k M) :
    ∃ J U M e, Window (flip G) J k M ∧ ReadyForPacking (flip G) J U k M e ∧
      LinkSupply (flip G) J k e U := by
  obtain ⟨S,u,c,h,hm⟩ := ht.minimal C
  obtain ⟨hac,hmc⟩ := h.small hm ht.orient est
  obtain ⟨J,y,a⟩ := h.access hm ht.orient
  have w := a.reverse ht h hm
  have bound : b * c u ≤ k := by
    have := Nat.mul_lt_mul_of_pos_left hmc hb
    rw [Nat.mul_assoc] at small
    omega
  obtain ⟨e,K,label,large,me,gr⟩ := search J (c u) bound
    ⟨w.orient,w.strong,w.pos,w.degree,w.short⟩
  obtain ⟨U,ready,links⟩ := a.prepare w h hm hac large me gr
  exact ⟨J,U,c u,e,w,ready,links⟩

end Jackson
