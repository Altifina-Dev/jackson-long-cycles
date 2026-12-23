import Jackson.SubstitutionHall
import Jackson.Selection

/-! Simultaneous choices and disjoint detours. The size of the ambient
graph plays no role in the bound on the number of tests. -/

namespace Jackson.Substitution

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
  {S T A R X B : Finset V} {x y : V} {p : List V} {m b r t : ℕ}

theorem parameters (b : ℕ) (hb : 0 < b) (M : ℕ) :
    ∃ r₀, ∀ r ≥ r₀, ∃ t : ℕ,
      0 < t ∧ M ≤ 4*(2*b)*t ∧ 2*(4*(2*b)*t) ≤ r ∧ b*r + b*r*r ≤ 2^t := by
  let c := 32*b
  let q₀ := 4 + M + 2*b*(2*c)*(2*c)
  refine ⟨q₀*c, ?_⟩
  intro r hr
  let q := r / c
  have hc : 0 < c := by unfold c; omega
  have hq : q₀ ≤ q := (Nat.le_div_iff_mul_le hc).mpr hr
  have hq4 : 4 ≤ q := by unfold q₀ at hq; omega
  have low : c*q ≤ r := Nat.mul_div_le r c
  have high : r < (q+1)*c := by
    by_contra hn
    have := (Nat.le_div_iff_mul_le hc).mpr (Nat.le_of_not_gt hn)
    exact (Nat.not_succ_le_self q) this
  have upper : r ≤ (2*c)*q := by
    exact high.le.trans (by nlinarith [Nat.mul_le_mul_right c hq4])
  have hrpos : 1 ≤ r := (show 1 ≤ c*q from Nat.mul_pos hc (by omega)).trans low
  refine ⟨2*q, by omega, ?_, ?_, ?_⟩
  · have hpos : 1*q ≤ b*q := Nat.mul_le_mul_right q hb
    unfold q₀ at hq
    have hmq : M ≤ q := by omega
    nlinarith only [hpos, hmq, hq4]
  · unfold c at low
    nlinarith only [low]
  · have sq := square_bound q hq4
    have coeff : 2*b*(2*c)*(2*c) ≤ q*q := by
      have := Nat.mul_le_mul_right q hq4
      unfold q₀ at hq
      omega
    calc
      _ ≤ 2*b * (r*r) := by nlinarith [Nat.mul_le_mul_left (b*r) hrpos]
      _ ≤ 2*b * (((2*c)*q)*((2*c)*q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul upper upper)
      _ = (2*b*(2*c)*(2*c))*(q*q) := by ring
      _ ≤ (2^q)*(2^q) := Nat.mul_le_mul (coeff.trans sq) sq
      _ = 2^(2*q) := by rw [← pow_add, two_mul]

/-- Selection without replacement. Each test initially has at least
r successes. At most half this many vertices are selected. -/
theorem sample_tests {I : Type*} (tests : Finset I) (good : I → V → Prop)
    (hb : 0 < b) (cap : T.card ≤ b*r)
    (many : 2*(4*(2*b)*t) ≤ r) (few : tests.card ≤ 2^t)
    (hne : tests.Nonempty) (each : ∀ i ∈ tests, r ≤ (T.filter (good i)).card) :
    ∃ X ⊆ T, X.card = 4*(2*b)*t ∧ ∀ i ∈ tests, t ≤ (X.filter (good i)).card := by
  obtain ⟨i, hi⟩ := hne
  have hcard := (each i hi).trans (card_filter_le _ _)
  apply Selection.simultaneous (fun X => X ⊆ T) (empty_subset _) (by omega : 0 < 2*b) few
  intro U sub small
  have hp : (T \ U).Nonempty := by
    have := card_sdiff_add_card_eq_card sub
    apply card_pos.mp
    omega
  refine ⟨T \ U, hp, ?_, ?_⟩
  · intro j hj
    have cover : T.filter (good j) ⊆ (T \ U).filter (good j) ∪ U := by
      intro v hv
      obtain ⟨hv, h⟩ := mem_filter.mp hv
      by_cases hu : v ∈ U
      · exact mem_union_right _ hu
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, hu⟩, h⟩)
    have := (each j hj).trans ((card_le_card cover).trans (card_union_le _ _))
    apply (card_le_card sdiff_subset).trans
    apply cap.trans
    rw [Nat.mul_comm 2 b, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro v hv
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    exact ⟨hn, insert_subset hv sub⟩

/-- Extend a simultaneous linkage of the selected active vertices
by singleton paths at all other positions. -/
theorem assign {Y : Finset V} (hp : Path G S x y p) (hY : ∀ v ∈ Y, v ∈ p)
    (L : Links G (S \ p.toFinset) R (fun i : Y => i.val)) :
    ∃ D : Detours G S p, (∀ v ∈ Y, D.finish v ∈ R ∧ 1 < (D.leg v).length) ∧
      ∀ v ∉ Y, D.finish v = v := by
  let leg := fun v => if h : v ∈ Y then v :: L.path ⟨v,h⟩ else [v]
  let last := fun v => if h : v ∈ Y then L.last ⟨v,h⟩ else v
  have fresh (i : Y) (w) (h : w ∈ p) : w ∉ L.path i :=
    fun hw => (mem_sdiff.mp ((L.valid i).inside _ hw)).2 (List.mem_toFinset.mpr h)
  have valid (v) (hv : v ∈ p) : Path G S v (last v) (leg v) := by
    by_cases h : v ∈ Y
    · simp only [leg, last, dite_eq_left h]
      exact ((L.valid ⟨v,h⟩).mono sdiff_subset).cons (hp.inside v hv) (L.initial ⟨v,h⟩)
        (fresh _ v (hY v h))
    · simp only [leg, last, dite_eq_right h]
      exact Path.singleton (hp.inside v hv)
  have mem (v w) (h : w ∈ leg v) : w = v ∨ ∃ h : v ∈ Y, w ∈ L.path ⟨v,h⟩ := by
    unfold leg at h
    split at h
    · rename_i hY
      exact (List.mem_cons.mp h).imp_right fun hw => ⟨hY,hw⟩
    · exact .inl (List.mem_singleton.mp h)
  have dis (u) (hu : u ∈ p) (v) (hv : v ∈ p) (hne : u ≠ v) : List.Disjoint (leg u) (leg v) := by
    intro w hw hw'
    rcases mem _ _ hw with rfl | ⟨a, ha⟩
    · rcases mem _ _ hw' with he | ⟨b, hb⟩
      · exact hne he
      · exact fresh _ _ hu hb
    · rcases mem _ _ hw' with rfl | ⟨b, hb⟩
      · exact fresh _ _ hv ha
      · exact L.dis _ _ (fun he => hne (congrArg Subtype.val he)) ha hb
  refine ⟨⟨last, leg, valid, dis⟩, ?_, ?_⟩
  · intro v hv
    change last v ∈ R ∧ 1 < (leg v).length
    simp only [last, leg, dite_eq_left hv, List.length_cons]
    exact ⟨L.terminal _, Nat.succ_lt_succ (L.valid _).positive⟩
  · intro v hv
    exact dite_eq_right hv

universe u

def passes (G : V → V → Prop) (s : V → V) (rank : V → ℕ) (U : Finset V)
    (z v : V) := G z (s v) ∧ (z ∈ U ∨ rank v < rank z)

/-- All active starts admit robust returns, so the path can be
lengthened. The hypotheses keep only the size and deletion-order
facts needed to apply the two Hall matchings. -/
theorem robust_extension (b : ℕ) (hb : 0 < b) :
    ∃ r₀, ∀ r ≥ r₀, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {S T A R : Finset V} {x y : V} {p : List V} (s : V → V) (rank : V → ℕ),
      Path G S x y p → (∀ i (hi : i+1 < p.length), s p[i] = p[i+1]) →
      (∀ v ∈ T, v ∈ p ∧ v ≠ y) → T.card ≤ b*r →
      A.Nonempty → A ⊆ T → R ⊆ S \ p.toFinset →
      (∀ v ∈ T \ A, r ≤ (T.filter (fun w => G v (s w) ∧ rank w < rank v)).card) →
      (∀ z ∈ R, r ≤ (T.filter (fun w => G z (s w))).card) →
      (∀ v ∈ A, Survives G (S \ p.toFinset) R v r) →
      ∃ q, Path G S x y q ∧ p.length < q.length := by
  obtain ⟨M, extend⟩ := Detours.ordered.{u} (4*(2*b)) (by omega)
  obtain ⟨r₀, choose_t⟩ := parameters b hb M
  refine ⟨r₀+1, ?_⟩
  intro r hr V inst G S T A R x y p s rank hp succ sub cap active asub rs direct many robust
  obtain ⟨t, ht, hM, upper, poly⟩ := choose_t r (by omega)
  obtain ⟨U, us, usize, survive⟩ := bounded_returns robust
  let tests := (T \ A) ∪ U
  let good := passes G s rank U
  have few : tests.card ≤ 2^t := by
    apply le_trans _ poly
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_le_card sdiff_subset).trans cap)
      (usize.trans (Nat.mul_le_mul_right _ ((card_le_card asub).trans cap)))
  have ne : tests.Nonempty := by
    obtain ⟨v, hv⟩ := active
    obtain ⟨_, z, _, _, _, hz⟩ := survive v hv ∅ (empty_subset _) (by simp; omega)
    exact ⟨z, mem_union_right _ hz⟩
  have freq : ∀ i ∈ tests, r ≤ (T.filter (good i)).card := by
    intro v hv
    rcases mem_union.mp hv with hn | hu
    · apply (direct v hn).trans
      apply card_le_card
      intro w hw
      obtain ⟨hw, e, h⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hw, e, .inr h⟩
    · apply (many v (us hu)).trans
      apply card_le_card
      intro w hw
      obtain ⟨hw, e⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hw, e, .inl hu⟩
  obtain ⟨X, xt, size, hit⟩ := sample_tests tests good hb cap upper few ne freq
  let Y := X ∩ A
  have ys : Y ⊆ X := inter_subset_left
  have ya : Y ⊆ A := inter_subset_right
  have yr : Fintype.card ↥Y ≤ r := by
    rw [Fintype.card_coe]
    have := card_le_card ys
    omega
  have routes (v : Y) : Survives G (S \ p.toFinset) U v.val (Fintype.card ↥Y) :=
    fun F fs small => survive _ (ya v.property) F fs (small.trans_le yr)
  obtain ⟨L⟩ := links (fun v : Y => v.val) routes
  obtain ⟨D, extendY, idle⟩ := assign hp (Y := Y) (fun v hv => (sub v (xt (ys hv))).1) L
  apply extend hp D s rank X succ (fun v hv => sub v (xt hv)) (by omega)
  intro v hv
  rw [size]
  apply Nat.mul_le_mul_left
  by_cases h : v ∈ Y
  · obtain ⟨hu, gain⟩ := extendY v h
    apply (hit _ (mem_union_right _ hu)).trans
    apply card_le_card
    intro w hw
    obtain ⟨hw, e, _⟩ := mem_filter.mp hw
    exact mem_outNeighbors.mpr ⟨hw, e, .inl gain⟩
  · have hn : v ∈ T \ A := mem_sdiff.mpr ⟨xt hv, fun ha => h (mem_inter.mpr ⟨hv, ha⟩)⟩
    have hu : v ∉ U := fun hu => (mem_sdiff.mp (rs (us hu))).2
      (List.mem_toFinset.mpr (sub v (xt hv)).1)
    apply (hit _ (mem_union_left _ hn)).trans
    apply card_le_card
    intro w hw
    obtain ⟨hw, e, hlt⟩ := mem_filter.mp hw
    exact mem_outNeighbors.mpr ⟨hw, by rw [idle v h]; exact e, .inr (hlt.resolve_left hu)⟩

end Jackson.Substitution
