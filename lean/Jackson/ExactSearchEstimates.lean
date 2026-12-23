import Jackson.ExactSearch

/-!
# Quantitative steps in §§4.1 and 4.2

In the integer implementation the deletion and return thresholds can be
coarsened and all costs rounded together. The results below also give
the deletion margin and estimates (9)–(11) with the real parameters
of the manuscript. A and B here count edges.
-/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S T U : Finset V} {x y v : V} {p : List V} {s : V → V} {k : ℕ} {δ : ℝ}

/-- The combined supply at a deletion, before splitting into active vertices
and vertices with many arcs to successors of earlier deletions. -/
theorem deletion_margin (next : Immediate p s) (hp : Path G S x y p)
    (sub : ∀ v ∈ T, v ∈ p ∧ v ≠ y)
    (small : ((p.toFinset \ T).card : ℝ) ≤ δ*k/4)
    (many : (1-δ/4)*k ≤ ((outNeighbors G S v).card : ℝ))
    (few : ((outNeighbors G (U.image s) v).card : ℝ) < (1-δ)*k) :
    δ*k/2 ≤ ((outNeighbors G (S \ p.toFinset) v).card : ℝ) +
      ((T \ U).filter (fun w => G v (s w))).card := by
  let D := outNeighbors G (U.image s) v
  let W := p.toFinset \ T.image s
  let B := outNeighbors G (S \ p.toFinset) v
  let Y := (T \ U).filter (fun w => G v (s w))
  have hs : outNeighbors G S v ⊆ (D ∪ W) ∪ (B ∪ Y.image s) := by
    intro z hz
    obtain ⟨hz, e⟩ := mem_outNeighbors.mp hz
    by_cases h : z ∈ p.toFinset
    · by_cases ht : z ∈ T.image s
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
        by_cases hu : w ∈ U
        · exact mem_union_left _ (mem_union_left _
            (mem_outNeighbors.mpr ⟨mem_image_of_mem _ hu, e⟩))
        · exact mem_union_right _ (mem_union_right _
            (mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw, hu⟩, e⟩, rfl⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h, ht⟩))
    · exact mem_union_right _ (mem_union_left _
        (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨hz, h⟩, e⟩))
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le D W) (card_union_le B (Y.image s))))
  have hW : W.card = p.length - T.card := next.size hp sub
  have hY : (Y.image s).card ≤ Y.card := card_image_le
  have psub : T ⊆ p.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw).1
  rw [card_sdiff_of_subset psub, List.toFinset_card_of_nodup hp.nodup] at small
  have est : ((outNeighbors G S v).card : ℝ) ≤ D.card + (W.card : ℝ) +
      (B.card + ((Y.image s).card : ℝ)) := by exact_mod_cast hcard
  have prev : ((Y.image s).card : ℝ) ≤ Y.card := by exact_mod_cast hY
  rw [hW] at est
  change δ*k/2 ≤ (B.card : ℝ) + Y.card
  change (D.card : ℝ) < (1-δ)*k at few
  linarith

/-- The nonempty active set and the deletion ranks with threshold δk/4,
independently of the smaller return threshold ηk. -/
theorem active_ranks (next : Immediate p s) (hp : Path G S x y p)
    (sub : ∀ v ∈ T, v ∈ p ∧ v ≠ y) (ne : T.Nonempty)
    (small : ((p.toFinset \ T).card : ℝ) ≤ δ*k/4)
    (many : ∀ v ∈ T, (1-δ/4)*k ≤ ((outNeighbors G S v).card : ℝ))
    (fail : ¬∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ U,
      (1-δ)*k ≤ ((outNeighbors G (U.image s) v).card : ℝ)) :
    let A := T.filter (fun v => δ*k/4 ≤ ((outNeighbors G (S \ p.toFinset) v).card : ℝ))
    A.Nonempty ∧ ∃ rank : V → ℕ, ∀ v ∈ T \ A,
      δ*k/4 ≤ ((T.filter (fun w => G v (s w) ∧ rank w < rank v)).card : ℝ) := by
  intro A
  have step (U : Finset V) (us : U ⊆ T) (un : U.Nonempty) :
      ∃ v ∈ U, v ∈ A ∨ ⌈δ*k/4⌉₊ ≤ ((T \ U).filter (fun w => G v (s w))).card := by
    have low : ∃ v ∈ U, ((outNeighbors G (U.image s) v).card : ℝ) < (1-δ)*k := by
      by_contra! h
      exact fail ⟨U,us,un,h⟩
    obtain ⟨v,hv,few⟩ := low
    refine ⟨v,hv,or_iff_not_imp_left.mpr ?_⟩
    intro hn
    have ha : ((outNeighbors G (S \ p.toFinset) v).card : ℝ) < δ*k/4 :=
      lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨us hv,h⟩))
    apply Nat.ceil_le.mpr
    linarith [deletion_margin next hp sub small (many v (us hv)) few]
  obtain ⟨rank,hr⟩ := deletion_order (fun v w => G v (s w)) step
  refine ⟨?_,rank,fun v hv => Nat.ceil_le.mp (hr v hv)⟩
  obtain ⟨v,hv,ha | he⟩ := step T Subset.rfl ne
  · exact ⟨v,ha⟩
  · have zero := Nat.ceil_le.mp he
    simp at zero
    exact ⟨v,mem_filter.mpr ⟨hv,zero.trans (Nat.cast_nonneg _)⟩⟩

end Jackson.Substitution

namespace Jackson.Search

open Finset

/-- Edge lengths and the strict test (9). In particular each charged count
is below tk before adding the omitted children. -/
theorem budget_bound {t L A B g k : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hL : L = 3*k) (ha : A ≤ L) (hb : B ≤ L) (budget : (20/t)*g < L+A+B) :
    g < 3*L/(20/t) ∧ 3*L/(20/t) < t*k := by
  have pos : 0 < 20/t := by positivity
  constructor
  · apply (lt_div_iff₀ pos).mpr
    linarith
  · apply (div_lt_iff₀ pos).mpr
    rw [show t*k*(20/t) = 20*k by field_simp]
    linarith

/-- In either alternative the paid gain keeps the new test strict. -/
theorem keep_budget {Λ L A B g A' B' g' e : ℝ} (pos : 0 < Λ)
    (budget : Λ*g < L+A+B) (cost : g'-g ≤ e)
    (gain : Λ*e ≤ A'-A+(B'-B)) : Λ*g' < L+A'+B' := by
  linarith [mul_le_mul_of_nonneg_left cost pos.le]

/-- Equation (10), including the two comparisons used after (11).
The condition on n is automatic for large k when n ≥ μtk. -/
theorem error_estimate {Λ μ n η k : ℝ} (large : 1 ≤ Λ)
    (scale : μ = 1/(32*Λ^2)) (cut : η*k ≤ μ*n) (nlow : 8*Λ*(Λ+1) < n) :
    let h : ℝ := ⌊n/(4*Λ)⌋₊
    let E := 2*μ*n + 2*η*k + 1
    Λ*E ≤ n/(8*Λ) + Λ ∧ n/(8*Λ) + Λ < h ∧ μ*n < h ∧
      Λ*(h+E) < n/4 + h ∧ n/4 + h < n-h := by
  intro h E
  have lp : 0 < Λ := by linarith
  have np : 0 < n := (show 0 < 8*Λ*(Λ+1) by positivity).trans nlow
  have mp : 0 < μ := by rw [scale]; positivity
  have lhs : Λ*E ≤ n/(8*Λ) + Λ := by
    have ident : Λ*(4*μ*n + 1) = n/(8*Λ) + Λ := by
      rw [scale]
      field_simp
      ring
    rw [← ident]
    apply mul_le_mul_of_nonneg_left _ lp.le
    unfold E
    linarith
  have lo : n/(4*Λ) < h+1 := Nat.lt_floor_add_one _
  have hi : h ≤ n/(4*Λ) := Nat.floor_le (by positivity)
  have pay : n/(8*Λ) + Λ < h := by
    have sep : Λ+1 < n/(8*Λ) := (lt_div_iff₀ (by positivity : 0 < 8*Λ)).mpr (by linarith)
    rw [show n/(4*Λ) = 2*(n/(8*Λ)) by field_simp; norm_num] at lo
    linarith
  have part : Λ*h ≤ n/4 := by
    have := (le_div_iff₀ (show 0 < 4*Λ by positivity)).mp hi
    linarith
  have hp : 0 ≤ h := Nat.cast_nonneg _
  have near : μ*n < h := by
    have ident : 4*Λ*μ*n = n/(8*Λ) := by rw [scale]; field_simp; norm_num
    have mult : μ*n ≤ 4*Λ*(μ*n) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  refine ⟨lhs,pay,near,by linarith,?_⟩
  linarith [le_mul_of_one_le_left hp large]

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {H J K R F : Finset V}
    {r p v : V} {z l f : List V} {s : V → V} {t h k : ℕ} {μ η : ℝ}

/-- The loss inequality (11). The term for the interval I⁺ counts only
actual children there. The hypotheses on F and on T⁺ are strict. -/
theorem loss_estimate (hp : Path G J r p z) (hs : Substitution.Immediate z s)
    (sub : K ⊆ J) (extend : ∀ a ∈ f, a ∈ J) (hv : v ∈ K)
    (closed : Circle.Closed G (((J \ (R \ z.toFinset)) \ z.toFinset) \ F) K)
    (small : (R.card : ℝ) ≤ μ*z.length) (cut : (F.card : ℝ) < η*k)
    (few : ((outNeighbors G (((z.drop h).toFinset.erase p).image s) v).card : ℝ) < η*k) :
    ((charged G H K (l ++ f) t v).card : ℝ) - (charged G H J l t v).card ≤
      (outNeighbors G ((z.take h).toFinset.image s) v).card + μ*z.length + 2*η*k + 1 := by
  let I := outNeighbors G ((z.take h).toFinset.image s) v
  let Y := outNeighbors G (((z.drop h).toFinset.erase p).image s) v
  have cover : outNeighbors G (J \ K) v ⊆ (R ∪ F) ∪ (Y ∪ insert r I) := by
    intro w hw
    obtain ⟨hw,ed⟩ := mem_outNeighbors.mp hw
    obtain ⟨wj,wk⟩ := mem_sdiff.mp hw
    by_cases hrf : w ∈ R ∪ F
    · exact mem_union_left _ hrf
    apply mem_union_right
    have onz : w ∈ z := by
      by_contra off
      apply wk
      apply closed v hv w _ ed
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨wj,fun h =>
        hrf (mem_union_left _ (mem_sdiff.mp h).1)⟩,fun h => off (List.mem_toFinset.mp h)⟩,
        fun h => hrf (mem_union_right _ h)⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp onz
    by_cases late : h < i
    · exact mem_union_left _ (mem_outNeighbors.mpr ⟨late_position hp hs hi late,ed⟩)
    apply mem_union_right
    cases i with
    | zero =>
      have first := hp.first
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at first
      exact mem_insert.mpr (.inl (Option.some.inj first))
    | succ i =>
      have mem : z[i] ∈ z.take h :=
        List.mem_iff_getElem.mpr ⟨i,by rw [List.length_take]; omega,List.getElem_take⟩
      exact mem_insert_of_mem (mem_outNeighbors.mpr
        ⟨mem_image.mpr ⟨_,List.mem_toFinset.mpr mem,hs i hi⟩,ed⟩)
  have cost := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le R F)
      ((card_union_le Y _).trans (Nat.add_le_add_left (card_insert_le _ _) _))))
  have increase := (card_le_card (charge_growth (H := H) (p := l) (v := v) (t := t) sub extend)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left cost _))
  have est : ((charged G H K (l ++ f) t v).card : ℝ) ≤
      (charged G H J l t v).card + ((R.card + (F.card : ℝ)) +
        (Y.card + ((I.card : ℝ) + 1))) := by exact_mod_cast increase
  change (Y.card : ℝ) < η*k at few
  change _ ≤ (I.card : ℝ) + μ*z.length + 2*η*k + 1
  linarith

/-- The order of parameter choices in §4.2. The threshold is chosen
before n and applies throughout the whole permitted interval. -/
theorem real_parameters (δ : ℝ) (low : 0 < δ) (high : δ ≤ 1/100) :
    let t := δ/100
    let Λ := 20/t
    let μ := 1/(32*Λ^2)
    let η := μ^2*t
    0 < η ∧ η < δ/10 ∧ μ < t ∧ 1 ≤ Λ ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℝ, μ*t*k ≤ n → n ≤ 3*k →
        let h : ℝ := ⌊n/(4*Λ)⌋₊
        let q : ℝ := ⌈(1-10*t)*k⌉₊
        η*k ≤ μ*n ∧ 8*Λ*(Λ+1) < n ∧ h+1 ≤ δ*k/4 ∧
          5*t*k < k-q ∧ (1-δ/4)*k ≤ q-3*t*k-μ*n := by
  intro t Λ μ η
  have tp : 0 < t := by unfold t; positivity
  have ts : t ≤ 1/100 := by unfold t; linarith
  have lp : 0 < Λ := by unfold Λ; positivity
  have lg : 1 ≤ Λ := (le_div_iff₀ tp).mpr (by linarith)
  have mp : 0 < μ := by unfold μ; positivity
  have ms : μ < t := by
    apply (div_lt_iff₀ (show 0 < 32*Λ^2 by positivity)).mpr
    have eq : t*Λ = 20 := by unfold Λ; field_simp
    linarith [congrArg (fun x => x*Λ) eq]
  have ep : 0 < η := by unfold η; positivity
  have es : η < δ/10 := by
    have ml : μ^2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_right ml tp.le
    change μ^2*t < δ/10
    rw [show δ = 100*t by unfold t; ring]
    linarith
  refine ⟨ep,es,ms,lg,⌈(8*Λ*(Λ+1)+1)/(μ*t)⌉₊,?_⟩
  intro k hk n small cap h q
  have wide : 8*Λ*(Λ+1)+1 ≤ μ*t*k := by
    rw [mul_comm (μ*t)]
    exact (div_le_iff₀ (mul_pos mp tp)).mp (Nat.ceil_le.mp hk)
  have huge : 8*Λ*(Λ+1) < n := by linarith
  have ample : 1 ≤ t*k := by
    have ml : μ ≤ 1 := by linarith
    have ml' := mul_le_of_le_one_left (show 0 ≤ t*k by positivity) ml
    linarith [show 0 < 8*Λ*(Λ+1) by positivity]
  have nn : 0 ≤ n := (show 0 ≤ μ*t*k by positivity).trans small
  have exact_δ : δ = 100*t := by unfold t; ring
  have maxh : h ≤ t*k := by
    apply (Nat.floor_le (show 0 ≤ n/(4*Λ) by positivity)).trans
    apply (div_le_iff₀ (by positivity : 0 < 4*Λ)).mpr
    rw [show t*k*(4*Λ) = 80*k by unfold Λ; field_simp; ring]
    linarith
  have qq : (1-10*t)*k ≤ q := Nat.le_ceil _
  have top : q < (1-10*t)*k + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have smallR : μ*n ≤ t*(3*k) := mul_le_mul ms.le cap nn tp.le
  rw [exact_δ]
  refine ⟨?_,huge,by linarith,by linarith,by linarith⟩
  unfold η
  linarith [mul_le_mul_of_nonneg_left small mp.le]

end Jackson.Search
