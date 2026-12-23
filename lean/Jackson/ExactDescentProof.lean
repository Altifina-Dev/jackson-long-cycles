import Jackson.ExactDescentExterior
import Jackson.ExactDescentSource
import Jackson.Conclusion
import Jackson.CompleteGroups
import Jackson.Search
import Jackson.RootedFinish

/-!
# Completing the deduction in §2

Choose one positive error function for every smaller degree. Minimize
over the lists representing actual paths from s. Use the same score
in the bound on cycles and in the final packing.
-/

namespace Jackson.ExactDescent
open Finset
universe u

/-- A single error function valid for every graph and every parameter up to d.
The last clause is C(d) = o(d) in integer tolerances. -/
theorem uniform_errors (rooted : RootedAsymptotic.{u}) :
    ∃ C : ℕ → ℕ, (∀ d, 0 < C d ∧ ∀ {V : Type u} (G : V → V → Prop),
      Oriented G → RootedEstimate G d (C d)) ∧
      ∀ n : ℕ, 0 < n → ∃ d₀ : ℕ, ∀ d ≥ d₀, n * C d ≤ d := by
  classical
  let Good := fun d c : ℕ => 0 < c ∧ ∀ {V : Type u} (G : V → V → Prop),
    Oriented G → RootedEstimate G d c
  have ex : ∀ d, ∃ c, Good d c := by
    intro d
    refine ⟨2*d+1, Nat.succ_pos _, ?_⟩
    intro V G _ S x t _ _ hx _ ht _
    exact ⟨x,[x],Path.singleton hx,by omega⟩
  refine ⟨fun d => Nat.find (ex d), fun d => Nat.find_spec (ex d), ?_⟩
  intro n hn
  obtain ⟨d₀,f⟩ := uniform_rooted rooted n hn
  refine ⟨max d₀ n,?_⟩
  intro d hd
  obtain ⟨c,small,est⟩ := f d (by omega)
  have hc : Good d (max 1 c) := by
    refine ⟨by omega,?_⟩
    intro V G ho S x t hs size hx ht le test
    obtain ⟨y,p,hp,hb⟩ := est G ho hs size hx ht le test
    exact ⟨y,p,hp,by omega⟩
  refine (Nat.mul_le_mul_left n (Nat.find_min' (ex d) hc)).trans ?_
  rcases Nat.le_total c 1 with h | h
  · rw [max_eq_left h,Nat.mul_one]
    omega
  rwa [max_eq_right h]

variable {V : Type u} [DecidableEq V] {G : V → V → Prop} {W S J K : Finset V}
  {α : V → ℕ} {r v y : V} {k d A C e b M f L : ℕ} {p q : List V} {label : V → V}

/-- Every approach to a first contact has the same length bound, whether
or not it is one of the chosen entrances. -/
theorem all_entrances {ι : Type*} {group : V → ι}
    (a : Access G S J v y d M) (sub : K ⊆ J)
    (ent : TwoEntrances G (insert y J) K y group)
    (cross : Crossings G K group f) (he : f + L = 2*d)
    {x : V} (hp : Entrance G (insert y J) K y x p) : M + p.length ≤ L := by
  obtain ⟨g,h,B,Q,hb,hq,hne,_⟩ := ent
  by_cases eq : group x = group g
  · obtain ⟨_,hl,len⟩ := cross.between hp.target hq.target (fun e => hne (eq.symm.trans e))
    exact a.approach sub hp hl len he
  obtain ⟨_,hl,len⟩ := cross.between hp.target hb.target eq
  exact a.approach sub hp hl len he

/-- Lemma 4 and Lemma 5 feed the packing interface with the same M.
The first removal is at most one group. Later removals are part of packing. -/
theorem prepare {P : Finset V → Prop}
    (ht : Target G W r α (k+1) A) (h : Qualifies G W α (k+1) A C S v p)
    (hm : Least G W α (k+1) A C S) (tr : Trimmed G α A S p)
    (a : Access G S J v y (k+1) (A+p.length)) (hac : A ≤ C)
    (small : 100*e < k) (hc : A+p.length ≤ e)
    (gr : Groups (flip G) J K label k e P) :
    ∃ U, ReadyForPacking (flip G) J U k (A+p.length) e ∧ P U := by
  have w := reversed ht h hm a
  obtain ⟨T,ts,_,drop,ent⟩ := exists_two_entrances a.outside gr.sub gr.size a.after gr.exits
  have tj := ts.trans gr.sub
  obtain ⟨size,⟨c,hp,len⟩,cross,long,robust⟩ := gr.robust T ⟨ts,drop⟩
  have cap := w.cycle_bound tj hp
  let L := 2*(k+1) - (T.card - 2)
  have he : T.card-2 + L = 2*(k+1) := by unfold L; omega
  have hL : 2*L + 8 ≤ e := by omega
  obtain ⟨b,g,B,Q,hb,hq,hne,dis⟩ := ent
  let X := interiors J T B Q
  have xs : X ⊆ J \ T := inter_subset_left
  obtain ⟨xsize,ext⟩ := h.exterior ht hm tr a hac tj hb hq hne dis cross he (by omega)
  obtain ⟨b,c,roots⟩ := w.root_pair
  obtain ⟨E,es,full⟩ := roots.full_outside_contacts w.strong tj
    (card_pos.mp (by omega)) long
  obtain ⟨U,us,eu,loss,ul,prop⟩ := robust E es
  have le := card_le_card us
  refine ⟨U,⟨us.trans tj,small,hc,by omega,by omega,ul,?_,?_⟩,prop⟩
  · exact fun z hz => full z (us hz) (fun hze => disjoint_left.mp eu hze hz)
  · refine ⟨X ∪ (T \ U),?_,?_,?_⟩
    · exact union_subset (xs.trans (sdiff_subset_sdiff_right _ us)) (sdiff_subset_sdiff_left _ tj)
    · have := card_sdiff_add_card_eq_card us
      have := card_union_le X (T \ U)
      change X.card ≤ 2*L at xsize
      omega
    · intro q hq
      have eq : U ∪ (X ∪ (T \ U)) = T ∪ X := by
        ext z
        simp only [mem_union,mem_sdiff]
        have hus : z ∈ U → z ∈ T := fun hmem => us hmem
        tauto
      rw [eq] at hq
      have := ext q.reverse hq.reverse
      simp only [List.length_reverse] at this
      omega

/-- Finite contradiction on the actual minimizing list. -/
theorem impossible (ht : Target G W r α (k+1) A) (est : RootedEstimate G (k+1) C)
    (hb : 0 < b) (small : (b*3)*C ≤ k+1)
    (search : ∀ J, ∀ M : ℕ, b*M ≤ k → SearchInput (flip G) J k M →
      HasGroups (flip G) J k M) : False := by
  obtain ⟨S,u,p,raw,tr,least⟩ := source_minimum ht C
  have h := qualifies_iff.mpr raw
  have hm : Least G W α (k+1) A C S :=
    fun T v l cand => least T v _ (qualifies_iff.mp cand)
  obtain ⟨_,_,hac,hmc⟩ := h.lemma2 ht hm tr est
  obtain ⟨J,y,a⟩ := h.access ht hm tr
  have w := reversed ht h hm a
  have bound : b * (A+p.length) ≤ k := by
    have := Nat.mul_lt_mul_of_pos_left hmc hb
    rw [Nat.mul_assoc] at small
    omega
  obtain ⟨e,K,label,large,me,gr⟩ := search J (A+p.length) bound
    ⟨w.orient,w.strong,w.pos,w.degree,w.short⟩
  obtain ⟨U,ready,links⟩ := prepare ht h hm tr a hac large me gr
  exact w.impossible ready links

/-- The deduction from the reduction, rooted estimate and group search.
Packing is discharged in `Window.impossible`. -/
theorem of_estimates (reduce : Reduction.{u}) (rooted : RootedAsymptotic.{u})
    (search : GroupSearch.{u}) : JacksonLarge.{u} := by
  classical
  obtain ⟨b,hb,k₀,find⟩ := search
  obtain ⟨C,common,rate⟩ := uniform_errors rooted
  obtain ⟨d₀,small⟩ := rate (b*3) (by omega)
  refine ⟨max 10 (max d₀ (k₀+1)),?_⟩
  intro d hd V G S host
  cases d with
  | zero => omega
  | succ k =>
    by_contra no
    have cap : ∀ p, Cycle G S p → p.length ≤ 2*(k+1) :=
      fun p hp => Nat.le_of_not_gt fun hgt => no ⟨p,hp,hgt⟩
    obtain ⟨W,r,α,A,ht⟩ := reduce (by omega) host cap
    exact impossible ht ((common (k+1)).2 G host.orient) hb (small (k+1) (by omega))
      (fun J M le => find k (by omega) M le (flip G) J)

/-- Theorem 1 via the path minimum and both actual entrances of §2. -/
theorem jackson_large : JacksonLarge.{u} :=
  of_estimates reduction (successor_search.rooted exclude_rooted)
    (successor_search.groups complete_groups)

end Jackson.ExactDescent
