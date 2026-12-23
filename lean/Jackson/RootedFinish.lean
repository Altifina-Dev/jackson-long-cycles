import Jackson.RootedMax
import Jackson.Prescribe
import Jackson.TwoPaths
import Jackson.SearchUse

/-!
# The contradiction at the rooted minimum

Use the prescribed path once to force full degree at y. This leaves an
exterior parent of y even after an arbitrary single deletion. Two disjoint
paths can now be found. Prescribe the one ending at z and prepend the one
ending at y. Its start has degree less than D but admits a return longer
than D, contradicting the original indegree condition.
-/

namespace Jackson
namespace Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B : Finset V}
variable {r x y z e : V} {D n C : ℕ}

theorem Least.y_full (h : Least G S B r x y z e D n C) :
    D ≤ (inNeighbors G S y).card := by
  obtain ⟨_, p, hp, low, count⟩ := h.path_z h.z_rest
  obtain ⟨q, hq, len, _⟩ := h.prescribe h.z_rest h.five_at_e hp low count
  have hret := h.floor (mem_field.mp h.toProfile.left_parent.1).2.1 hq
  omega

theorem Least.impossible (h : Least G S B r x y z e D n C) : False := by
  let Y := exterior S B r x
  let K := rest S B r x y
  let T := K.filter (fun v =>
    (inNeighbors G S v).card < D ∧ 2 ≤ (inNeighbors G B v).card)
  have ht : T ⊆ Y := (Finset.filter_subset _ _).trans rest_sub
  have hr : r ∉ Y := fun hm => (mem_field.mp (exterior_sub hm)).2.1 rfl
  have hy : y ∈ Y := h.toBlock.y_exterior
  have hz : z ∈ Y := rest_sub h.z_rest
  have hmany : 1 < (inNeighbors G Y y).card := by
    have := h.y_full
    have := h.small
    have := h.y_parents
    unfold Y
    omega
  have avoid : ∀ a ∈ Y, ∃ t ∈ T, ∃ v p, (v = y ∨ v = z) ∧ Path G (Y.erase a) t v p := by
    intro a _
    by_cases he : a = y
    · subst a
      obtain ⟨t, p, hp, low, count⟩ := h.path_z h.z_rest
      exact ⟨t, Finset.mem_filter.mpr ⟨hp.start_in, low, count⟩, z, p, .inr rfl, hp⟩
    obtain ⟨v, hv, hva⟩ := Finset.exists_mem_ne hmany a
    obtain ⟨hv, ev⟩ := mem_inNeighbors.mp hv
    have hvy : v ≠ y := fun e => h.noLoop y (mem_field.mp (exterior_sub hy)).1 (e ▸ ev)
    have hvk : v ∈ K := Finset.mem_erase.mpr ⟨hvy, hv⟩
    obtain ⟨t, ht, p, hp, low, count, _⟩ := h.path_y he ⟨v, hvk, hva, ev⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, low, count⟩, y, p, .inl rfl, hp⟩
  obtain ⟨t, hty, u, huz, p, q, hp, hq, dis⟩ :=
    two_paths hr ht hy hz h.different avoid
  have hq' : Path G K u z q := by
    refine { hq with inside := ?_ }
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun e => dis hp.end_mem (e ▸ ha), hq.inside a ha⟩
  obtain ⟨_, hu, count⟩ := Finset.mem_filter.mp huz
  obtain ⟨l, hl, len, inside⟩ := h.prescribe h.z_rest h.five_at_e hq' hu count
  have hd : List.Disjoint p l := by
    intro a ha hm
    obtain ⟨haf, hab⟩ := mem_exterior.mp (hp.inside a ha)
    obtain ⟨_, har, hax⟩ := mem_field.mp haf
    rcases inside _ hm with hb | hq | he | he
    · exact hab hb
    · exact dis ha hq
    · exact hax he
    exact har he
  have hsub : Y ⊆ S := fun _ h => (mem_field.mp (exterior_sub h)).1
  have htr := (mem_field.mp (exterior_sub hp.start_in)).2.1
  have hf := h.floor htr ((hp.mono hsub).continueTo hl hd)
  have low := (Finset.mem_filter.mp hty).2.1
  rw [List.length_append] at hf
  rw [List.length_cons] at len
  omega

end Rooted

/-- The auxiliary minimum in §5 is impossible under the uniform search
estimate. The same constant is used at every smaller degree in range. -/
theorem exclude_rooted : ExcludeRootedMinimum := by
  classical
  intro V d C hC search G S r x D hm
  obtain ⟨y, z, h⟩ := hm.profile hC search
  obtain ⟨B, b⟩ := h.block
  obtain ⟨_, l⟩ := b.least_in
  exact l.impossible

end Jackson
