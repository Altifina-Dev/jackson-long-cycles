import Jackson.RootedChange

/-!
# The starting data for the source deletion in §5.3

The minimum has a strong oriented part F after removal of r and x.
The minimum indegree there, measured in the original graph, is attained
at a parent z of x and lies between 4 and D − 18. The children of r
inside F have degree D and contain a directed cycle.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S : Finset V}
variable {r x y z a v : V} {n C D : ℕ}

theorem Minimum.root_cycle (h : Minimum G S r x D n C) (hC : 100 ≤ C) :
    ∃ p, Cycle G (outNeighbors G S r) p ∧ 3 ≤ p.length := by
  let R := outNeighbors G S r
  obtain ⟨p, hp⟩ := h.reaches x h.parent
  obtain ⟨a, _, _, ha, e, _⟩ := hp.uncons h.distinct.symm
  have hr : R.Nonempty := ⟨a, mem_outNeighbors.mpr ⟨ha.start_in, e⟩⟩
  obtain ⟨T, ⟨v, hv⟩, sub, strong, closed⟩ := exists_source (flip G) hr
  obtain ⟨hvs, erv⟩ := mem_outNeighbors.mp (sub hv)
  obtain ⟨w, hws, erw, ev⟩ := (h.children hC hvs erv).2
  have hw := closed w (mem_outNeighbors.mpr ⟨hws, erw⟩) v hv ev
  obtain ⟨q, hq⟩ := strong v hv w hw
  have hq' : Path G R w v q.reverse := hq.reverse.mono sub
  refine ⟨_, ⟨w, v, hq', ev⟩, ?_⟩
  have hwv : w ≠ v := fun e => h.noLoop v hvs (e ▸ ev)
  have hvx : v ≠ x := fun e => h.noBack (e ▸ erv)
  have hwx : w ≠ x := fun e => h.noBack (e ▸ erw)
  have hn : ¬ G w v := fun ew => (h.opposite v hvs w hws ev ew).elim
    (fun h => hvx h.1) (fun h => hwx h.1)
  obtain ⟨b, l, he, hl, eb, _⟩ := hq'.uncons hwv
  rw [he, List.length_cons]
  exact Nat.succ_le_succ (hl.two_vertices (fun e => hn (e ▸ eb)))

theorem erase_loss (G : V → V → Prop) (S : Finset V) (a v : V) :
    (inNeighbors G S v).card ≤ (inNeighbors G (S.erase a) v).card + 1 := by
  have sub : inNeighbors G S v ⊆ insert a (inNeighbors G (S.erase a) v) := by
    intro b hb
    obtain ⟨hb, e⟩ := mem_inNeighbors.mp hb
    by_cases he : b = a
    · exact Finset.mem_insert.mpr (.inl he)
    exact Finset.mem_insert_of_mem (mem_inNeighbors.mpr ⟨Finset.mem_erase.mpr ⟨he, hb⟩, e⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem Minimum.four_in_field (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (hv : v ∈ fieldSet S r x) : 4 ≤ (inNeighbors G S v).card := by
  obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne
    (show 1 < (inNeighbors G S x).card by rw [h.two]; decide) v
  obtain ⟨p, hp⟩ := h.field_strong hC v hv a (h.toBase.field_parent ha)
  have sub : fieldSet S r x ⊆ S := fun _ h => (mem_field.mp h).1
  have hnx : x ∉ p := fun hm => (mem_field.mp (hp.inside x hm)).2.2 rfl
  have hnr : r ∉ p ++ [x] := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (mem_field.mp (hp.inside r hm)).2.1 rfl
    exact h.distinct (List.mem_singleton.mp hm).symm
  have hp' := (hp.mono sub).snoc h.parent (mem_inNeighbors.mp ha).2 hnx
  have hf := h.floor (mem_field.mp hv).2.1 (hp'.snoc h.root h.edge hnr)
  have hlen := hp.two_vertices hav.symm
  have hl := h.toCounter.large hC
  simp only [List.length_append, List.length_singleton] at hf
  omega

structure Profile (G : V → V → Prop) (S : Finset V) (r x y z : V) (D n C : ℕ) : Prop
    extends Minimum G S r x D n C where
  error : 100 ≤ C
  search : Uniform V n C
  field : Strong G (fieldSet S r x)
  parentSet : inNeighbors G S x = {y, z}
  different : y ≠ z
  least : ∀ a ∈ fieldSet S r x, (inNeighbors G S z).card ≤ (inNeighbors G S a).card
  low : (inNeighbors G S z).card + 18 ≤ D
  four : 4 ≤ (inNeighbors G S z).card
  cycle : ∃ p, Cycle G (outNeighbors G S r) p ∧ 3 ≤ p.length

theorem Minimum.profile (h : Minimum G S r x D n C) (hC : 100 ≤ C) (search : Uniform V n C) :
    ∃ y z, Profile G S r x y z D n C := by
  let F := fieldSet S r x
  have hF : F.Nonempty := h.toBase.field_nonempty
  have sub : F ⊆ S := fun _ h => (mem_field.mp h).1
  have hx : x ∉ F := fun h => (mem_field.mp h).2.2 rfl
  obtain ⟨z, hz, least⟩ := F.exists_min_image (fun z => (inNeighbors G S z).card) hF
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
  exact ⟨y, z, h, hC, search, h.field_strong hC,
    h.toBase.parents hys hzs hyz ey ez, hyz, least, low, h.four_in_field hC hz, h.root_cycle hC⟩

end Jackson.Rooted
