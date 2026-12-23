import Jackson.ExactSearch
import Jackson.RootedFinish

/-!
# Lemma 16, §5.1 and the final bound of §5.4

The function C is chosen independently of all graphs and roots. At n it
works for every degree up to n, including degrees in the initial range.
The extremal path orders use the original graph and count vertices.
-/

namespace Jackson.Rooted

open Finset Filter Asymptotics
universe u

variable {V : Type*} {G : V → V → Prop} {S : Finset V}
    {r v x : V} {D n C : ℕ} {p : List V}

/-- H(r) in the paper. The order of a path between fixed endpoints is
orderTo, so λ(v) is orderTo G S v r. -/
noncomputable def orderFrom (G : V → V → Prop) (S : Finset V) (r : V) :=
  S.sup (fun v => orderTo G S r v)

theorem from_bound (hp : Path G S r v p) : p.length ≤ orderFrom G S r :=
  (order_bound hp).trans (le_sup (f := fun a => orderTo G S r a) hp.end_in)

theorem from_spec (hs : Strong G S) (hr : r ∈ S) :
    ∃ v p, Path G S r v p ∧ p.length = orderFrom G S r ∧
      ∀ a q, Path G S r a q → q.length ≤ p.length := by
  obtain ⟨p,⟨v,hp⟩,best⟩ := longest_path (fun p => ∃ a, Path G S r a p) S.card
    ⟨_,r,Path.singleton hr⟩ (by rintro _ ⟨_,h⟩; exact h.card_bound)
  refine ⟨v,p,hp,le_antisymm (from_bound hp) ?_,fun a q hq => best q ⟨a,hq⟩⟩
  apply Finset.sup_le
  intro a ha
  obtain ⟨q,hq,eq,_⟩ := order_spec (hs r hr a ha)
  exact eq.symm.trans_le (best _ ⟨a,hq⟩)

theorem floor_iff (hs : Strong G S) (hr : r ∈ S) :
    Floor G S r D ↔ ∀ v ∈ S, v ≠ r →
      min D (orderTo G S v r) ≤ (inNeighbors G S v).card := by
  constructor
  · intro hf v hv ne
    obtain ⟨p,hp,eq,_⟩ := order_spec (hs v hv r hr)
    rw [← eq]
    exact hf ne hp
  · intro h v p ne hp
    exact (min_le_min_left _ (order_bound hp)).trans (h v hp.start_in ne)

/-- Equation (15) with λ equal to the true maximum, including the case
where several distinct paths attain the maximum. -/
theorem Minimum.exact_order (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (hv : v ∈ S) (ne : v ≠ r) :
    (inNeighbors G S v).card = min D (orderTo G S v r) := by
  obtain ⟨p,hp,eq⟩ := h.exact_degree hC hv ne
  exact le_antisymm (eq.trans_le (min_le_min_left _ (order_bound hp)))
    ((floor_iff h.strong h.root).mp h.floor v hv ne)

/-- The ordinary indegree search at every degree in the comparison range. -/
def Common (n C : ℕ) : Prop := 100 ≤ C ∧ ∀ V : Type u, Uniform V n C

theorem common_bound (m : ℕ) (hm : 100 ≤ m) :
    ∃ t₀ : ℕ, ∀ n : ℕ, Common.{u} n (2*t₀ + 100 + 2*(n/m)) := by
  obtain ⟨t₀,est⟩ := successor_search.{u}.from_root hm
  refine ⟨t₀,?_⟩
  intro n
  refine ⟨by omega,?_⟩
  intro V F T t ori strong tp le deg v hv
  by_cases h : t₀ ≤ t
  · obtain ⟨w,p,hp,len⟩ := est t h tp F T ori strong deg v hv
    have : t/m ≤ n/m := Nat.div_le_div_right le
    exact ⟨w,p,hp,by omega⟩
  exact ⟨v,_,Path.singleton hv,by omega⟩

/-- A single error function. Minimizing the budget makes every reciprocal
estimate apply to that same function. The final additive 40 is included. -/
theorem common_error :
    ∃ C : ℕ → ℕ, (∀ n, Common.{u} n (C n)) ∧
      ∀ j : ℕ, 0 < j → ∃ n₀, ∀ n ≥ n₀, j*(C n + 40) ≤ n := by
  classical
  have some_budget (n : ℕ) : ∃ c, Common.{u} n c := by
    obtain ⟨t₀,h⟩ := common_bound.{u} 100 le_rfl
    exact ⟨_,h n⟩
  let C := fun n => Nat.find (some_budget n)
  refine ⟨C,fun n => Nat.find_spec (some_budget n),?_⟩
  intro j _
  let m := 4*j + 100
  obtain ⟨t₀,h⟩ := common_bound.{u} m (by unfold m; omega)
  refine ⟨2*(2*t₀ + 140)*j,?_⟩
  intro n hn
  have best : C n ≤ 2*t₀ + 100 + 2*(n/m) := Nat.find_min' (some_budget n) (h n)
  have div := (Nat.mul_le_mul_right (n/m) (by unfold m; omega : 4*j ≤ m)).trans
    (Nat.mul_div_le n m)
  have small := Nat.mul_le_mul_left j best
  linarith only [hn,div,small]

/-- Convert the uniform integer estimates into the real little-o notation. -/
theorem sublinear_of_reciprocal {E : ℕ → ℕ}
    (bound : ∀ j : ℕ, 0 < j → ∃ n₀, ∀ n ≥ n₀, j*E n ≤ n) :
    (fun n => (E n : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
  apply isLittleO_iff.mpr
  intro ε pos
  let j := ⌈1/ε⌉₊
  have jp : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have scale : 1 ≤ (j : ℝ)*ε := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  obtain ⟨n₀,h⟩ := bound j jp
  apply eventually_atTop.mpr
  refine ⟨n₀,?_⟩
  intro n hn
  rw [Real.norm_natCast, Real.norm_natCast]
  have le : (j : ℝ)*E n ≤ n := by exact_mod_cast h n hn
  have upper := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α := ℝ) (E n))
  linarith only [upper,mul_le_mul_of_nonneg_left le pos.le]

/-- The strict opposite of (12) throughout the chosen degree range. -/
theorem Common.strict (h : Common.{u} n C) {V : Type u} {G : V → V → Prop}
    {S : Finset V} {r : V} (ho : Oriented G) (hs : Strong G S) (size : 2 ≤ S.card)
    (hr : r ∈ S) (le : D ≤ n) (hf : Floor G S r D) :
    2*D < orderFrom G S r + C + 40 := by
  by_contra! short
  have low : 2 ≤ D := by omega
  obtain ⟨H,T,x,counter,_⟩ := oriented_counter ho hs size hr low le hf
    (fun _ _ hp => (Nat.add_le_add_right (Nat.add_le_add_right (from_bound hp) C) 40).trans short)
  obtain ⟨F,U,v,a,t,minimum⟩ := counter.minimize
  exact exclude_rooted h.1 (h.2 V) F U v a t minimum

/-- The normalization in §5.1 preserves an arbitrary specified parent
of the root and any fixed simple path to that parent. -/
theorem normalize_at (hor : Oriented G) (hs : Strong G S) (hr : r ∈ S)
    (hD : 2 ≤ D) (hf : Floor G S r D) (hx : x ∈ S) (ex : G x r) {q : List V}
    (hq : Path G S r x q) :
    ∃ (H : V → V → Prop) (T : Finset V), Aux H T r x D ∧ T ⊆ S ∧
      (∀ u v, H u v → G u v) ∧ Path H T r x q := by
  classical
  have hxr : x ≠ r := fun e => hor ex (by rw [e] at ex ⊢; exact ex)
  obtain ⟨a, l, rfl, hl, ea, hxl⟩ := hq.unsnoc hxr.symm
  have htwo : 2 ≤ (inNeighbors G S x).card := by
    have hxret := (Path.singleton (G := G) hx).snoc hr ex (by simp [Ne.symm hxr])
    exact (le_min hD (by simp : 2 ≤ ([x] ++ [r]).length)).trans (hf hxr hxret)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne htwo a
  obtain ⟨hbs, eb⟩ := mem_inNeighbors.mp hb
  let H := thin G r x a b
  have sub : ∀ i j, H i j → G i j := fun _ _ h => h.1
  have eH : H x r := ⟨ex, fun _ => rfl, fun e => False.elim (hxr e.symm)⟩
  have only : ∀ i ∈ S, H i r → i = x := fun _ _ h => h.2.1 rfl
  have heq : inNeighbors H S x = {a, b} := by
    ext i
    simp only [mem_inNeighbors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2.2.2 rfl
    rintro (rfl | rfl)
    · exact ⟨hl.end_in, ea, fun e => False.elim (hxr e), fun _ => Or.inl rfl⟩
    exact ⟨hbs, eb, fun e => False.elim (hxr e), fun _ => Or.inr rfl⟩
  have hs2 : (inNeighbors H S x).card = 2 := by
    rw [heq, Finset.card_pair hba.symm]
  have retained : Path H S r x (l ++ [x]) := by
    have hl' : Path H S r a l := by
      apply hl.change_arcs
      intro i _ j hj hne e
      exact ⟨e, fun h => False.elim (hne h), fun h => False.elim (hxl (h ▸ hj))⟩
    exact hl'.snoc hx ⟨ea, fun e => False.elim (hxr e), fun _ => .inl rfl⟩ hxl
  have base : Base H S r x D := by
    refine ⟨hr, hx, hxr, eH, fun e => hor ex e.1, only, hs2,
      fun _ _ e => hor e.1 e.1, fun _ _ _ _ e e' => False.elim (hor e.1 e'.1), ?_, ?_⟩
    · intro w q hwr hq
      by_cases hwx : w = x
      · subst w
        rw [return_two only hxr hq, hs2]
        exact min_le_right _ _
      have he : inNeighbors H S w = inNeighbors G S w := by
        ext i
        simp only [mem_inNeighbors, H, thin, hwr, hwx, false_implies, and_true]
      rw [he]
      exact hf hwr (hq.change_arcs (fun i _ j _ _ e => sub i j e))
    · intro w hw
      obtain ⟨q, hq⟩ := hs r hr w hw
      have hroot : ∃ l, Path H S r r l := ⟨_, Path.singleton hr⟩
      apply hq.propagate (fun i => ∃ l, Path H S r i l) hroot _ w hq.end_mem
      intro i _ j hj e _ hi
      by_cases hjr : j = r
      · exact hjr.symm ▸ hroot
      by_cases hjx : j = x
      · exact hjx.symm ▸ (show ∃ l, Path H S r x l from ⟨_,retained⟩)
      obtain ⟨l, hl⟩ := hi
      exact hl.reach_snoc hj ⟨e, fun h => False.elim (hjr h), fun h => False.elim (hjx h)⟩
  exact ⟨H,_,base.trim,fun _ h => (mem_ancestors.mp h).1,sub,
    retained.between_ancestors base.trim.parent⟩

variable [DecidableEq V] {z : V}

/-- Any minimizer z on F is a parent of x and may be used in §5.3. -/
theorem Minimum.profile_at (h : Minimum G S r x D n C) (hC : 100 ≤ C) (search : Uniform V n C)
    (hz : z ∈ fieldSet S r x)
    (least : ∀ a ∈ fieldSet S r x, (inNeighbors G S z).card ≤ (inNeighbors G S a).card) :
    ∃ y, Profile G S r x y z D n C := by
  let F := fieldSet S r x
  have hF : F.Nonempty := h.toBase.field_nonempty
  have sub : F ⊆ S := fun _ h => (mem_field.mp h).1
  have hx : x ∉ F := fun h => (mem_field.mp h).2.2 rfl
  have low : (inNeighbors G S z).card + 18 ≤ D := by
    obtain ⟨a, ha, hle⟩ := h.toCounter.internal hC search hF sub hx
    have h1 := erase_loss G S r a
    have h2 := erase_loss G (S.erase r) x a
    have h3 := least a ha
    have hl := h.toCounter.large hC
    change (inNeighbors G ((S.erase r).erase x) a).card ≤ D - 20 at hle
    omega
  obtain ⟨hzs, hzr, hzx⟩ := mem_field.mp hz
  have ez := h.least_sends hC hzs hzr hzx (by omega)
    (fun a ha hr hx => least a (mem_field.mpr ⟨ha, hr, hx⟩))
  obtain ⟨y, hy, hyz⟩ := Finset.exists_mem_ne
    (show 1 < (inNeighbors G S x).card by rw [h.two]; decide) z
  obtain ⟨hys, ey⟩ := mem_inNeighbors.mp hy
  exact ⟨y, h, hC, search, h.field_strong hC,
    h.toBase.parents hys hzs hyz ey ez, hyz, least, low, h.four_in_field hC hz, h.root_cycle hC⟩

end Jackson.Rooted

namespace Jackson
open Filter Asymptotics Rooted
universe u

/-- Lemma 16. The same choice of C works for all graphs and roots.
In particular taking n = D gives H(r) > 2D − C(D) − 40. -/
theorem lemma16 :
    ∃ C : ℕ → ℕ, ((fun n => (C n : ℝ)) =o[atTop] (fun n => (n : ℝ))) ∧
      ((fun n => ((C n + 40 : ℕ) : ℝ)) =o[atTop] (fun n => (n : ℝ))) ∧
      (∀ n, Common.{u} n (C n)) ∧
      ∀ n D : ℕ, 0 < D → D ≤ n → ∀ {V : Type u} (G : V → V → Prop) (S : Finset V)
        (r : V), Oriented G → Strong G S → 2 ≤ S.card → r ∈ S →
        (∀ v ∈ S, v ≠ r → min D (orderTo G S v r) ≤ (inNeighbors G S v).card) →
        2*D < orderFrom G S r + C n + 40 := by
  obtain ⟨C,common,estimate⟩ := common_error.{u}
  refine ⟨C,sublinear_of_reciprocal ?_,sublinear_of_reciprocal (E := fun n => C n+40) estimate,
    common,?_⟩
  · intro j hj
    obtain ⟨n₀,h⟩ := estimate j hj
    exact ⟨n₀,fun n hn => (Nat.mul_le_mul_left j (Nat.le_add_right (C n) 40)).trans (h n hn)⟩
  · intro n D _ le V G S r ho hs size hr deg
    exact (common n).strict ho hs size hr le ((floor_iff hs hr).mpr deg)

end Jackson
