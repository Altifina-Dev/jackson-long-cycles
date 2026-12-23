import Jackson.Search

/-!
# Lemma 11, integral form with a witness on the whole path

The transfer, departure and minimum arguments here retain the same successor
function throughout. At the final transfer we keep the proof of immediacy
for every nonfinal position, including those outside the selected set.
-/

namespace Jackson.Search

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {D J K R U T : Finset V} {x r p a v : V} {z q : List V} {s : V → V}
    {h u e d i : ℕ}

theorem transferImmediate (hp : Path G J r p z) (hh : h+1 < z.length)
    (hs : Substitution.Immediate z s) (hq : Path G D a x q)
    (pre : z.drop h <+: q) (sub : U ⊆ (z.drop h).toFinset.erase p) (ne : U.Nonempty) :
    ∃ t, Substitution.Immediate q t ∧ Successors G q.toFinset x t U ∧ U.image t = U.image s := by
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
  refine ⟨t, ht, ⟨List.mem_toFinset.mpr hq.end_mem, sub', ne, ?_, ?_⟩, ?_⟩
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

universe u

/-- Apply the uniform departure lemma on the eligible suffix. -/
theorem departImmediate (b : ℕ) (hb : 0 < b) :
    ∃ e₀, ∀ e ≥ e₀, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {D J R : Finset V} {x r p : V} {z : List V} (d h u : ℕ),
      Path G J r p z → (∀ l, Path G J r p l → l.length ≤ z.length) →
      h+1 < z.length → z.length ≤ b*e →
      (∀ v ∈ J, d+(h+1)+2*e+R.card ≤ (outNeighbors G J v).card) →
      (∃ a q, Path G D a x q ∧ z.drop h <+: q) →
      (∀ a q s U, Path G D a x q → Substitution.Immediate q s →
        Successors G q.toFinset x s U →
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
    obtain ⟨t, ht, succ, same⟩ := transferImmediate hp hh hs hq pre usub ne
    exact False.elim (no _ _ _ _ hq ht succ (by rwa [same]))
  · exact of_escape hp hs esc u

end Jackson.Search

namespace Jackson
open Search
universe u

/-- The immediate successor function is valid at every nonterminal position. -/
theorem immediate_search :
  ∀ n : ℕ, 100 ≤ n → ∃ d₀ : ℕ, ∀ d ≥ d₀, 0 < d →
    ∀ {V : Type u} [DecidableEq V] (D : V → V → Prop) (J : Finset V) (x : V),
      Oriented D → Strong D J → x ∈ J →
      (∀ a ∈ J, d ≤ (outNeighbors D J a).card) →
      (∀ a p, Path D J a x p → p.length ≤ 3*d) →
      ∃ a p s U, Path D J a x p ∧ Substitution.Immediate p s ∧
        Successors D p.toFinset x s U ∧
        ∀ v ∈ U, n * (d - (outNeighbors D (U.image s) v).card) ≤ d := by
  intro n hn
  obtain ⟨b,hb,chooseSize⟩ := numbers n hn
  obtain ⟨e₀,leave⟩ := Search.departImmediate.{u} b hb
  obtain ⟨k₀,parameters⟩ := chooseSize e₀
  refine ⟨k₀,?_⟩
  intro k hk _ V dec G D x ho hs hx deg cap
  obtain ⟨e,he,t,q,d,L,m,num⟩ := parameters k hk
  by_contra fail
  have no : ∀ a z s U, Path G D a x z → Substitution.Immediate z s →
      Successors G z.toFinset x s U →
      (∀ v ∈ U, d ≤ (outNeighbors G (U.image s) v).card) → False := by
    intro a z s U path imm succ row
    exact fail ⟨a,z,s,U,path,imm,succ,fun v hv =>
      (Nat.mul_le_mul_left n (Nat.sub_le_sub_left (row v hv) k)).trans num.goal⟩
  obtain ⟨H,setup⟩ := exit_setup hs hx ho deg cap num.exit
  obtain ⟨J,y,r,s,p,l,tr,least⟩ := minimize setup num.exit t L
  have cycle := tr.cycle least num setup cap
  obtain ⟨w,z,R,cont⟩ := continuation hs cap (tr.sub.trans setup.sub) tr.strong tr.entry.target
    tr.start tr.exit tr.only cycle num.scale num.large
  obtain ⟨h,u,hh,sz,cost,early,late,small,large⟩ :=
    num.est _ cont.lower cont.upper _ cont.small
  have after : z.length < m*h := late.trans_le (Nat.mul_le_mul_left m early)
  obtain ⟨z',path,pre,_⟩ := cont.follow h (by omega) after
  have floor : ∀ v ∈ J, d+(h+1)+2*e+R.card ≤ (outNeighbors G J v).card := by
    intro v hv
    have := tr.degree num setup cap v hv
    have := num.rich
    omega
  obtain ⟨K,dep⟩ := leave e he d h u cont.path cont.longest hh sz floor ⟨_,z',path,pre⟩ no
  exact tr.impossible least num setup cap cont dep cost early late small large

end Jackson
