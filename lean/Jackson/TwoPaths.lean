import Jackson.SubstitutionHall

/-!
Two disjoint paths for the rooted comparison in §5.
Give the auxiliary root precisely the possible starts as children.
Two copies of the root in the Hall argument guarantee distinct ends.
-/

namespace Jackson
open Finset

theorem two_paths {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S T : Finset V} {r y z : V}
    (hr : r ∉ S) (_ht : T ⊆ S) (hy : y ∈ S) (_hz : z ∈ S) (_hne : y ≠ z)
    (avoid : ∀ a ∈ S, ∃ t ∈ T, ∃ v p, (v = y ∨ v = z) ∧ Path G (S.erase a) t v p) :
    ∃ t ∈ T, ∃ u ∈ T, ∃ p q, Path G S t y p ∧ Path G S u z q ∧ List.Disjoint p q := by
  let H (a b : V) := if a = r then b ∈ T else G a b
  have int (a b : V) (ha : a ∈ S) : H a b ↔ G a b := by
    simp [H, show a ≠ r from fun h => hr (h ▸ ha)]
  have robust : Substitution.Survives H S {y,z} r 2 := by
    intro F hF small
    have cover : ∃ a ∈ S, ∀ b ∈ F, b = a := by
      rcases F.eq_empty_or_nonempty with h | ⟨a, ha⟩
      · exact ⟨y, hy, by simp [h]⟩
      exact ⟨a, hF ha, fun b hb => card_le_one.mp (by omega) b hb a ha⟩
    obtain ⟨a, ha, sub⟩ := cover
    obtain ⟨t, ht, v, p, hv, hp⟩ := avoid a ha
    have inc : S.erase a ⊆ S \ F := by
      intro b hb
      obtain ⟨hne, hm⟩ := mem_erase.mp hb
      exact mem_sdiff.mpr ⟨hm, fun h => hne (sub b h)⟩
    refine ⟨t, v, p, by simpa [H] using ht, ?_, by simpa using hv⟩
    exact { hp.mono inc with chain := hp.chain.imp_of_mem_imp fun a b ha _ e =>
      (int a b (erase_subset _ _ (hp.inside a ha))).mpr e }
  obtain ⟨L⟩ := Substitution.links (G := H) (B := S) (R := {y,z})
    (fun _ : Fin 2 => r) (fun _ => by rw [Fintype.card_fin]; exact robust)
  have init (i) : L.first i ∈ T := by simpa [H] using L.initial i
  have term (i) : L.last i = y ∨ L.last i = z := by simpa using L.terminal i
  have valid (i) : Path G S (L.first i) (L.last i) (L.path i) :=
    { L.valid i with chain := (L.valid i).chain.imp_of_mem_imp fun a b ha _ e =>
        (int a b ((L.valid i).inside a ha)).mp e }
  have ne : L.last 0 ≠ L.last 1 := fun h =>
    L.dis 0 1 (by decide) (valid 0).end_mem (h.symm ▸ (valid 1).end_mem)
  have ordered : ∃ i j, i ≠ j ∧ L.last i = y ∧ L.last j = z := by
    rcases term 0 with h | h
    · exact ⟨0, 1, by decide, h, (term 1).resolve_left fun e => ne (h.trans e.symm)⟩
    exact ⟨1, 0, by decide, (term 1).resolve_right fun e => ne (h.trans e.symm), h⟩
  obtain ⟨i, j, ij, hi, hj⟩ := ordered
  refine ⟨_, init i, _, init j, L.path i, L.path j, ?_, ?_, L.dis i j ij⟩
  · simpa only [hi] using valid i
  · simpa only [hj] using valid j

end Jackson
