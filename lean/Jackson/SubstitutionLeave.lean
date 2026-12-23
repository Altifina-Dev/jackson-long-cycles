import Jackson.SubstitutionChoice
import Jackson.Minimum

/-!
Leaving a longest path between specified ends. Here r is the integer
return threshold, d is the desired successor degree and b bounds the
size of T in units of r.
-/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
  {S T A R X B : Finset V} {x y z : V} {p : List V} {d b r : ℕ} {s : V → V}

theorem deletion_order (rel : V → V → Prop)
    (step : ∀ U ⊆ T, U.Nonempty →
      ∃ v ∈ U, v ∈ A ∨ r ≤ ((T \ U).filter (rel v)).card) :
    ∃ rank : V → ℕ, ∀ v ∈ T \ A,
      r ≤ (T.filter (fun w => rel v w ∧ rank w < rank v)).card := by
  let Good := fun X : Finset V => X ⊆ T ∧ ∃ f : V → ℕ,
    (∀ v ∈ X, f v < X.card) ∧ ∀ v ∈ X \ A, r ≤ (X.filter (fun w => rel v w ∧ f w < f v)).card
  have init : Good ∅ := ⟨empty_subset _, fun _ => 0, by simp⟩
  obtain ⟨X, ⟨sub, f, small, ok⟩, best⟩ := Circle.longest_of_bounded
    Good Finset.card T.card ⟨∅, init⟩ (fun _ h => card_le_card h.1)
  by_cases he : X = T
  · subst X
    exact ⟨f, ok⟩
  have hne : (T \ X).Nonempty := by
    by_contra hn
    have := card_sdiff_add_card_eq_card sub
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty] at this
    exact he (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨u, hu, choice⟩ := step _ sdiff_subset hne
  obtain ⟨hut, hux⟩ := mem_sdiff.mp hu
  let g := fun v => if v = u then X.card else f v
  have old (v) (hv : v ∈ X) : g v = f v := ite_eq_right (fun h : v = u => hux (h ▸ hv))
  have larger : Good (insert u X) := by
    refine ⟨insert_subset hut sub, g, ?_, ?_⟩
    · intro v hv
      rw [card_insert_of_notMem hux]
      rcases mem_insert.mp hv with rfl | hv
      · simp [g]
      · rw [old v hv]
        exact (small v hv).trans (Nat.lt_succ_self _)
    · intro v hv
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
      rcases mem_insert.mp hv with rfl | hv
      · apply (choice.resolve_left hn).trans
        apply card_le_card
        intro w hw
        obtain ⟨hw, e⟩ := mem_filter.mp hw
        obtain ⟨hwt, hno⟩ := mem_sdiff.mp hw
        have hx : w ∈ X := by
          by_contra h
          exact hno (mem_sdiff.mpr ⟨hwt, h⟩)
        exact mem_filter.mpr ⟨mem_insert_of_mem hx, e, by rw [old w hx]; simpa [g] using small w hx⟩
      · apply (ok v (mem_sdiff.mpr ⟨hv, hn⟩)).trans
        apply card_le_card
        intro w hw
        obtain ⟨hw, e, hlt⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨mem_insert_of_mem hw, e, by rwa [old w hw, old v hv]⟩
  have := best _ larger
  rw [card_insert_of_notMem hux] at this
  omega

omit [DecidableEq V] in
theorem reach_sink (G : V → V → Prop) (B : Finset V) (x : V)
    (edge : ∃ y ∈ B, G x y) :
    ∃ K ⊆ B, K.Nonempty ∧ Strong G K ∧ Circle.Closed G B K ∧
      ∀ z ∈ K, ∃ y p, G x y ∧ Path G B y z p := by
  let X := B.filter (fun z => ∃ y p, G x y ∧ Path G B y z p)
  have sub : X ⊆ B := filter_subset _ _
  obtain ⟨y, hy, e⟩ := edge
  have hxy : y ∈ X := mem_filter.mpr ⟨hy, y, _, e, Path.singleton hy⟩
  obtain ⟨K, hne, hs, hstrong, closed⟩ := exists_source (flip G) (show X.Nonempty from ⟨y,hxy⟩)
  refine ⟨K, hs.trans sub, hne, ?_, ?_, fun _ hz => (mem_filter.mp (hs hz)).2⟩
  · intro a ha b hb
    obtain ⟨p, hp⟩ := hstrong b hb a ha
    exact ⟨_, hp.reverse⟩
  · intro a ha b hb e
    obtain ⟨u, p, hu, hp⟩ := (mem_filter.mp (hs ha)).2
    obtain ⟨q, hq⟩ := hp.reach_snoc hb e
    exact closed b (mem_filter.mpr ⟨hb, u, q, hu, hq⟩) a ha e

/-- The second outcome of Lemma gr:leave, with endpoints of the
exterior path explicitly recorded. -/
def Escape (G : V → V → Prop) (B T : Finset V) (s : V → V) (r : ℕ) : Prop :=
  ∃ x ∈ T, ∃ F ⊆ B, F.card < r ∧ ∃ K ⊆ B \ F, K.Nonempty ∧ Strong G K ∧
    Circle.Closed G (B \ F) K ∧
    (∃ y z p, G x y ∧ Path G (B \ F) y z p ∧ z ∈ K) ∧
    ∀ z ∈ K, (outNeighbors G (T.image s) z).card < r

theorem robust_of_no_escape (hne : ¬ Escape G B T s r)
    (hx : x ∈ T) (active : r ≤ (outNeighbors G B x).card) :
    Survives G B (B.filter (fun z => r ≤ (outNeighbors G (T.image s) z).card)) x r := by
  intro F sub small
  have child : ∃ y ∈ B \ F, G x y := by
    by_contra h
    have hs : outNeighbors G B x ⊆ F := by
      intro y hy
      obtain ⟨hy, e⟩ := mem_outNeighbors.mp hy
      by_contra hn
      exact h ⟨y, mem_sdiff.mpr ⟨hy, hn⟩, e⟩
    exact small.not_ge (active.trans (card_le_card hs))
  obtain ⟨K, ks, ⟨z, hz⟩, hstrong, closed, reach⟩ := reach_sink G _ x child
  by_contra hn
  obtain ⟨y, p, e, hp⟩ := reach z hz
  refine hne ⟨x, hx, F, sub, small, K, ks, ⟨z,hz⟩, hstrong, closed, ⟨y,z,p,e,hp,hz⟩, ?_⟩
  intro w hw
  obtain ⟨u, q, hu, hq⟩ := reach w hw
  by_contra h
  exact hn ⟨u,w,q,hu,hq,mem_filter.mpr ⟨(mem_sdiff.mp (ks hw)).1, by omega⟩⟩

def Immediate (p : List V) (s : V → V) : Prop :=
  ∀ i (hi : i+1 < p.length), s p[i] = p[i+1]

omit [DecidableEq V] in
theorem immediate_exists (hp : p.Nodup) : ∃ s, Immediate p s := by
  let s (v : V) := if h : ∃ i, ∃ hi : i+1 < p.length, p[i] = v then
      p[h.choose+1]'(h.choose_spec.choose) else v
  refine ⟨s, ?_⟩
  intro i hi
  have hex : ∃ j, ∃ hj : j+1 < p.length, p[j] = p[i] := ⟨i, hi, rfl⟩
  unfold s
  rw [dite_eq_left hex]
  exact hp.getElem_inj_iff.mpr (congrArg (· + 1) (hp.getElem_inj_iff.mp hex.choose_spec.choose_spec))

omit [DecidableEq V] in
theorem Immediate.at_vertex (next : Immediate p s) (hp : Path G S x y p)
    (hz : z ∈ p) (hne : z ≠ y) :
    ∃ i, ∃ hi : i+1 < p.length, p[i] = z ∧ p[i+1] = s z := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have hlt : i+1 < p.length := by
    by_contra hlo
    have := hp.last
    rw [List.getLast?_eq_getElem?, show p.length - 1 = i by omega,
      List.getElem?_eq_getElem hi] at this
    exact hne (Option.some.inj this)
  exact ⟨i, hlt, rfl, (next i hlt).symm⟩

theorem Immediate.size (next : Immediate p s) (hp : Path G S x y p)
    (sub : ∀ v ∈ T, v ∈ p ∧ v ≠ y) :
    (p.toFinset \ T.image s).card = p.length - T.card := by
  have hs : T.image s ⊆ p.toFinset := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    obtain ⟨i, hi, _, he⟩ := next.at_vertex hp (sub v hv).1 (sub v hv).2
    exact List.mem_toFinset.mpr (he ▸ List.getElem_mem hi)
  have hinj : Set.InjOn s ↑T := by
    intro u hu v hv he
    obtain ⟨i, hi, hu', ei⟩ := next.at_vertex hp (sub u hu).1 (sub u hu).2
    obtain ⟨j, hj, hv', ej⟩ := next.at_vertex hp (sub v hv).1 (sub v hv).2
    have hij := hp.nodup.getElem_inj_iff.mp (ei.trans (he.trans ej.symm))
    exact hu'.symm.trans ((hp.nodup.getElem_inj_iff.mpr (by omega)).trans hv')
  rw [card_sdiff_of_subset hs, card_image_iff.mpr hinj, List.toFinset_card_of_nodup hp.nodup]

theorem count_deletion {U : Finset V} (next : Immediate p s) (hp : Path G S x y p)
    (sub : ∀ v ∈ T, v ∈ p ∧ v ≠ y) (v : V)
    (many : d + (p.length - T.card) + 2*r ≤ (outNeighbors G S v).card)
    (few : (outNeighbors G (U.image s) v).card < d) :
    r ≤ (outNeighbors G (S \ p.toFinset) v).card ∨
    r ≤ ((T \ U).filter (fun w => G v (s w))).card := by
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
  change D.card < d at few
  change r ≤ B.card ∨ r ≤ Y.card
  omega

universe u

/-- Lemma gr:leave with integer thresholds. It suffices that the order of T
is bounded in units of r, and that removing the noneligible positions
leaves room for 2r choices beyond d. -/
theorem leave (b : ℕ) (hb : 0 < b) :
    ∃ r₀, ∀ r ≥ r₀, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {S T : Finset V} {x y : V} {p : List V} (s : V → V) (d : ℕ),
      Path G S x y p → (∀ q, Path G S x y q → q.length ≤ p.length) →
      Immediate p s → (∀ v ∈ T, v ∈ p ∧ v ≠ y) → T.Nonempty → T.card ≤ b*r →
      (∀ v ∈ T, d + (p.length - T.card) + 2*r ≤ (outNeighbors G S v).card) →
      (∃ U ⊆ T, U.Nonempty ∧ ∀ v ∈ U, d ≤ (outNeighbors G (U.image s) v).card) ∨
      Escape G (S \ p.toFinset) T s r := by
  obtain ⟨r₀, ext⟩ := robust_extension.{u} b hb
  refine ⟨r₀+1, ?_⟩
  intro r hr V inst G S T x y p s d hp best next sub hT size deg
  by_contra hno
  let B := S \ p.toFinset
  let A := T.filter (fun v => r ≤ (outNeighbors G B v).card)
  let R := B.filter (fun z => r ≤ (outNeighbors G (T.image s) z).card)
  have step (U : Finset V) (hs : U ⊆ T) (hne : U.Nonempty) :
      ∃ v ∈ U, v ∈ A ∨ r ≤ ((T \ U).filter (fun w => G v (s w))).card := by
    have bad : ∃ v ∈ U, (outNeighbors G (U.image s) v).card < d := by
      by_contra hn
      exact hno (.inl ⟨U, hs, hne, fun v hv =>
        le_of_not_gt (fun h => hn ⟨v, hv, h⟩)⟩)
    obtain ⟨v, hv, h⟩ := bad
    exact ⟨v, hv, (count_deletion next hp sub v (deg v (hs hv)) h).imp_left
      (fun h => mem_filter.mpr ⟨hs hv, h⟩)⟩
  obtain ⟨rank, direct⟩ := deletion_order (fun v w => G v (s w)) step
  have active : A.Nonempty := by
    obtain ⟨v, _, h | h⟩ := step T Subset.rfl hT
    · exact ⟨v, h⟩
    · simp at h
      omega
  have robust (v) (hv : v ∈ A) : Survives G B R v r :=
    robust_of_no_escape (fun h => hno (.inr h)) (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have many (z) (hz : z ∈ R) : r ≤ (T.filter (fun w => G z (s w))).card := by
    apply (mem_filter.mp hz).2.trans
    apply le_trans _ (card_image_le (f := s))
    apply card_le_card
    intro v hv
    obtain ⟨hv, e⟩ := mem_outNeighbors.mp hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, e⟩, rfl⟩
  obtain ⟨q, hq, hl⟩ := ext r (by omega) s rank hp next sub size active
    (filter_subset _ _) (filter_subset _ _) direct many robust
  exact hl.not_ge (best _ hq)

end Jackson.Substitution
