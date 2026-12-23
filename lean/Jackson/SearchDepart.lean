import Jackson.SearchExit
import Jackson.SubstitutionLeave
import Jackson.Successors

/-! Apply the departure lemma after discarding the continuation
outside the longest path. A successor witness on the retained suffix
would give a witness on a path to the specified target. -/

namespace Jackson.Search

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {D J K R U T : Finset V} {x r p a v : V} {z q : List V} {s : V → V}
    {h u e d i : ℕ}

structure DepartureResult (G : V → V → Prop) (J R : Finset V) (r : V) (z : List V)
    (K : Finset V) (h u e : ℕ) : Prop where
  sub : K ⊆ J
  nonempty : K.Nonempty
  strong : Strong G K
  offZ : ∀ v ∈ K, v ∉ z
  offR : ∀ v ∈ K, v ∉ R
  enter : ∃ a p, Entrance G J K r a p ∧ h+1 ≤ p.length
  loss : ∀ v ∈ K, (outNeighbors G (J \ K) v).card ≤ R.card + 2*e + h + 1
  cases : (∀ v ∈ K, (outNeighbors G (J \ K) v).card ≤ R.card + 2*e + u + 1) ∨
    ∃ i, u < i ∧ i ≤ h ∧ ∃ (hi : i < z.length) (v : V), v ∈ K ∧ G v z[i]

theorem transfer (hp : Path G J r p z) (hh : h+1 < z.length)
    (hs : Substitution.Immediate z s) (hq : Path G D a x q)
    (pre : z.drop h <+: q) (sub : U ⊆ (z.drop h).toFinset.erase p) (ne : U.Nonempty) :
    ∃ t, Successors G q.toFinset x t U ∧ U.image t = U.image s := by
  obtain ⟨t, ht⟩ := Substitution.immediate_exists hq.nodup
  have suf := Circle.suffix_path hp (i := h) (by omega)
  have ss : Substitution.Immediate (z.drop h) s := by
    intro i hi
    have hi' := hi
    rw [List.length_drop] at hi'
    rw [List.getElem_drop, List.getElem_drop]
    exact hs (h+i) (by omega)
  have agree (v) (hv : v ∈ U) :
      ∃ i, ∃ hi : i+1 < q.length, q[i] = v ∧ q[i+1] = s v := by
    obtain ⟨hn, hm⟩ := mem_erase.mp (sub hv)
    obtain ⟨i, hi, he, he'⟩ := ss.at_vertex suf (List.mem_toFinset.mp hm) hn
    obtain ⟨l, rfl⟩ := pre
    refine ⟨i, by rw [List.length_append]; omega, ?_, ?_⟩
    · rwa [List.getElem_append_left (by omega)]
    · rwa [List.getElem_append_left hi]
  have sub' : U ⊆ q.toFinset.erase x := by
    intro v hv
    obtain ⟨i, hi, he, _⟩ := agree v hv
    refine mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (he ▸ List.getElem_mem (by omega))⟩
    have hl := hq.last
    have hj : q.length - 1 < q.length := by omega
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj] at hl
    intro e
    have := hq.nodup.getElem_inj_iff.mp (he.trans (e.trans (Option.some.inj hl).symm))
    omega
  have step (v) (hv : v ∈ q.toFinset.erase x) :
      ∃ i, ∃ hi : i+1 < q.length, q[i] = v ∧ q[i+1] = t v := by
    obtain ⟨hn, hm⟩ := mem_erase.mp hv
    exact ht.at_vertex hq (List.mem_toFinset.mp hm) hn
  refine ⟨t, ⟨List.mem_toFinset.mpr hq.end_mem, sub', ne, ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨i, hi, he, he'⟩ := step v hv
    rw [← he', ← he]
    exact ⟨List.mem_toFinset.mpr (List.getElem_mem hi), hq.chain.getElem i hi⟩
  · intro v hv w hw he
    obtain ⟨i, hi, hv', ei⟩ := step v hv
    obtain ⟨j, hj, hw', ej⟩ := step w hw
    have := hq.nodup.getElem_inj_iff.mp (ei.trans (he.trans ej.symm))
    exact hv'.symm.trans ((hq.nodup.getElem_inj_iff.mpr (by omega)).trans hw')
  · apply image_congr
    intro v hv
    obtain ⟨i, hi, he, he'⟩ := agree v hv
    exact (congrArg t he.symm).trans ((ht i hi).trans he')

/-- Positions strictly after the first h+1 places are covered by
successors of the eligible vertices. -/
theorem late_position (hp : Path G J r p z) (hs : Substitution.Immediate z s)
    (hi : i < z.length) (hlt : h < i) :
    z[i] ∈ ((z.drop h).toFinset.erase p).image s := by
  obtain _ | i := i
  · omega
  have hi' : i < z.length := by omega
  have hmem : z[i] ∈ z.drop h := by
    refine List.mem_iff_getElem.mpr ⟨i-h, by rw [List.length_drop]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hp.nodup.getElem_inj_iff.mpr (by omega)
  refine mem_image.mpr ⟨z[i], mem_erase.mpr ⟨?_, List.mem_toFinset.mpr hmem⟩, hs i hi⟩
  have hl := hp.last
  have hj : z.length - 1 < z.length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hj] at hl
  intro e
  have := hp.nodup.getElem_inj_iff.mp (e.trans (Option.some.inj hl).symm)
  omega

/-- The excluded part of the continuation is disjoint from z.
Every lost child lies on z, the continuation, or the separator. -/
theorem of_escape (hp : Path G J r p z) (hs : Substitution.Immediate z s)
    (esc : Substitution.Escape G ((J \ (R \ z.toFinset)) \ z.toFinset)
      ((z.drop h).toFinset.erase p) s e) (u : ℕ) :
    ∃ K, DepartureResult G J R r z K h u e := by
  let T := (z.drop h).toFinset.erase p
  let B := (J \ (R \ z.toFinset)) \ z.toFinset
  obtain ⟨w, hw, F, _, small, K, ks, ne, strong, closed, ⟨y, v, q, edge, hq, hv⟩, few⟩ := esc
  have bsub : B ⊆ J := sdiff_subset.trans sdiff_subset
  have away (v) (hv : v ∈ B) : v ∉ z := fun h =>
    (mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
  have off (v) (hv : v ∈ K) : v ∉ z := away _ (mem_sdiff.mp (ks hv)).1
  have offR (v) (hv : v ∈ K) : v ∉ R := by
    obtain ⟨h, hn⟩ := mem_sdiff.mp (mem_sdiff.mp (ks hv)).1
    exact fun hr => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨hr, hn⟩)
  have count (v) (hv : v ∈ K) (j : ℕ)
      (early : ∀ i, ∀ hi : i < z.length, i ≤ h → G v z[i] → i ≤ j) :
      (outNeighbors G (J \ K) v).card ≤ R.card + 2*e + j + 1 := by
    let Y := outNeighbors G (T.image s) v
    let I := (z.take (j+1)).toFinset
    have cover : outNeighbors G (J \ K) v ⊆ (R ∪ F) ∪ (Y ∪ I) := by
      intro a ha
      obtain ⟨ha, edge⟩ := mem_outNeighbors.mp ha
      obtain ⟨haj, hak⟩ := mem_sdiff.mp ha
      by_cases hrf : a ∈ R ∪ F
      · exact mem_union_left _ hrf
      apply mem_union_right
      have haz : a ∈ z := by
        by_contra hn
        apply hak
        apply closed v hv a _ edge
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨haj, fun h =>
          hrf (mem_union_left _ (mem_sdiff.mp h).1)⟩, fun h => hn (List.mem_toFinset.mp h)⟩,
          fun h => hrf (mem_union_right _ h)⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haz
      by_cases hlate : h < i
      · exact mem_union_left _ (mem_outNeighbors.mpr ⟨late_position hp hs hi hlate, edge⟩)
      have := early i hi (by omega) edge
      refine mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, ?_⟩))
      exact List.getElem_take
    have bound := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le R F) (card_union_le Y I)))
    have iy : Y.card < e := few _ hv
    have ii : I.card ≤ j+1 := by
      unfold I
      rw [List.toFinset_card_of_nodup (hp.nodup.sublist (List.take_sublist _ _)),
        List.length_take]
      omega
    omega
  refine ⟨K, ks.trans (sdiff_subset.trans bsub), ne, strong, off, offR, ?_,
    fun v hv => count v hv h (fun _ _ h _ => h), ?_⟩
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_erase.mp hw).2)
    rw [List.getElem_drop] at he
    have hi' : h+i < z.length := by rw [List.length_drop] at hi; omega
    obtain ⟨a, l, hl⟩ := hq.enter hv
    have hpre := Circle.prefix_path hp hi'
    have dis : List.Disjoint (z.take (h+i+1)) l :=
      fun _ h h' => away _ (mem_sdiff.mp (hl.inside _ h')).1 (List.take_subset _ _ h)
    have hnew := hpre.append (hl.toPath.mono (sdiff_subset.trans bsub)) (he.symm ▸ edge) dis
    refine ⟨a, _, ⟨hnew, hl.target, ?_⟩, ?_⟩
    · intro t ht hk
      rcases List.mem_append.mp ht with h | h
      · exact False.elim (off _ hk (List.take_subset _ _ h))
      · exact hl.only _ h hk
    · rw [List.length_append, List.length_take_of_le hi']
      omega
  · apply or_iff_not_imp_right.mpr
    intro hn v hv
    apply count v hv u
    intro i hi hle edge
    by_contra hgt
    exact hn ⟨i, by omega, hle, hi, v, hv, edge⟩

universe u

/-- Apply the uniform departure lemma on the eligible suffix. -/
theorem depart (b : ℕ) (hb : 0 < b) :
    ∃ e₀, ∀ e ≥ e₀, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {D J R : Finset V} {x r p : V} {z : List V} (d h u : ℕ),
      Path G J r p z → (∀ l, Path G J r p l → l.length ≤ z.length) →
      h+1 < z.length → z.length ≤ b*e →
      (∀ v ∈ J, d+(h+1)+2*e+R.card ≤ (outNeighbors G J v).card) →
      (∃ a q, Path G D a x q ∧ z.drop h <+: q) →
      (∀ a q s U, Path G D a x q → Successors G q.toFinset x s U →
        (∀ v ∈ U, d ≤ (outNeighbors G (U.image s) v).card) → False) →
      ∃ K, DepartureResult G J R r z K h u e := by
  obtain ⟨e₀, leave⟩ := Substitution.leave.{u} b hb
  refine ⟨e₀, ?_⟩
  intro e he V inst G D J R x r p z d h u hp best hh size deg follow no
  obtain ⟨s, hs⟩ := Substitution.immediate_exists hp.nodup
  let T := (z.drop h).toFinset.erase p
  let H := J \ (R \ z.toFinset)
  have zH : Path G H r p z :=
    { hp with inside := fun v hv => mem_sdiff.mpr ⟨hp.inside v hv,
      fun h => (mem_sdiff.mp h).2 (List.mem_toFinset.mpr hv)⟩ }
  have order : T.card = z.length - h - 1 := by
    have hm := (Circle.suffix_path hp (i := h) (by omega)).end_mem
    unfold T
    rw [card_erase_of_mem (List.mem_toFinset.mpr hm),
      List.toFinset_card_of_nodup (hp.nodup.sublist (List.drop_sublist _ _)), List.length_drop]
  have sub (v) (hv : v ∈ T) : v ∈ z ∧ v ≠ p := by
    obtain ⟨hn, hm⟩ := mem_erase.mp hv
    exact ⟨List.drop_subset _ _ (List.mem_toFinset.mp hm), hn⟩
  have floor (v) (hv : v ∈ T) : d + (z.length - T.card) + 2*e ≤ (outNeighbors G H v).card := by
    have cover : outNeighbors G J v ⊆ outNeighbors G H v ∪ R := by
      intro w hw
      obtain ⟨hw, edge⟩ := mem_outNeighbors.mp hw
      by_cases hr : w ∈ R
      · exact mem_union_right _ hr
      exact mem_union_left _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr
        ⟨hw, fun h => hr (mem_sdiff.mp h).1⟩, edge⟩)
    have := (deg v (hp.inside v (sub v hv).1)).trans
      ((card_le_card cover).trans (card_union_le _ _))
    omega
  rcases leave e he s d zH (fun _ h => best _ (h.mono sdiff_subset))
      hs sub (card_pos.mp (by omega)) (by omega) floor with ⟨U, usub, ne, hit⟩ | esc
  · obtain ⟨a, q, hq, pre⟩ := follow
    obtain ⟨t, succ, same⟩ := transfer hp hh hs hq pre usub ne
    exact False.elim (no _ _ _ _ hq succ (by rwa [same]))
  · exact of_escape hp hs esc u

end Jackson.Search
