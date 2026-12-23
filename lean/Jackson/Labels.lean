import Jackson.JoinPaths
import Jackson.Trim
import Jackson.Groups

/-! Labels for the actual singleton and pair partition. -/
namespace Jackson.Pruning
open Finset Joining
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H B K : Finset V} {s l : V → V} {k E : ℕ} {a b x : V}

structure Labels (G : V → V → Prop) (K H B : Finset V) (s l : V → V) : Prop where
  base : Packing.Base G K H B s
  atVertex : ∀ v ∈ K, l v ∈ H ∧ (v = l v ∨ l v ∈ B ∧ v = s (l v))

theorem label_exists (base : Packing.Base G K H B s) : ∃ l, Labels G K H B s l := by
  classical
  have lab : ∀ v, ∃ i, v ∈ K → i ∈ H ∧ v ∈ block B s i := by
    intro v
    by_cases h : v ∈ K
    · obtain ⟨i,hi,hv⟩ := (blocks base).cover v h
      exact ⟨i,fun _ => ⟨hi,hv⟩⟩
    exact ⟨v,fun hv => (h hv).elim⟩
  choose l hl using lab
  exact ⟨l,base,fun v hv => ⟨(hl v hv).1,mem_block.mp (hl v hv).2⟩⟩

namespace Labels

theorem unique (h : Labels G K H B s l) (hv : x ∈ K) (ha : a ∈ H)
    (hx : x = a ∨ a ∈ B ∧ x = s a) : l x = a := by
  obtain ⟨hm,he⟩ := h.atVertex x hv
  exact Classical.byContradiction fun hn =>
    (blocks h.base).separate _ hm _ ha hn (mem_block.mpr he) (mem_block.mpr hx)

theorem atStart (h : Labels G K H B s l) (ha : a ∈ H) : l a = a :=
  h.unique (h.base.starts ha) ha (.inl rfl)

theorem atMate (h : Labels G K H B s l) (ha : a ∈ B) : l (s a) = a :=
  h.unique (mem_sdiff.mp (h.base.partner ha)).1 (h.base.paired ha) (.inr ⟨ha,rfl⟩)

theorem mem (h : Labels G K H B s l) (R : Finset V) :
    x ∈ kept H B R s ↔ x ∈ K ∧ l x ∉ R := by
  constructor
  · intro hx
    refine ⟨keep_sub h.base R hx,?_⟩
    rcases mem_union.mp hx with hx | hx
    · rw [h.atStart (mem_sdiff.mp hx).1]
      exact (mem_sdiff.mp hx).2
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [h.atMate (mem_sdiff.mp ha).1]
    exact (mem_sdiff.mp ha).2
  rintro ⟨hx,hn⟩
  obtain ⟨hi,he⟩ := h.atVertex x hx
  rcases he with he | ⟨hb,he⟩
  · exact mem_union_left _ (mem_sdiff.mpr ⟨he.symm ▸ hi,he.symm ▸ hn⟩)
  exact mem_union_right _ (mem_image.mpr ⟨l x,mem_sdiff.mpr ⟨hb,hn⟩,he.symm⟩)

theorem restrict (h : Labels G K H B s l) (R : Finset V) :
    Labels G (kept H B R s) (H \ R) (B \ R) s l := by
  refine ⟨keep h.base R,?_⟩
  intro v hv
  obtain ⟨hk,hn⟩ := (h.mem R).mp hv
  obtain ⟨hi,he⟩ := h.atVertex v hk
  exact ⟨mem_sdiff.mpr ⟨hi,hn⟩,he.imp_right fun hb => ⟨mem_sdiff.mpr ⟨hb.1,hn⟩,hb.2⟩⟩

theorem different (h : Labels G K H B s l) (g : GroupProfile G K H B s k E)
    (ho : Oriented G) (pos : 0 < E) (ha : a ∈ K) (hb : b ∈ K) (ne : l a ≠ l b) :
    ∃ p, Path G K a b p ∧ K.card ≤ p.length + 2 :=
  g.different ho pos (h.atVertex _ ha).1 (h.atVertex _ hb).1 ne
    (h.atVertex _ ha).2 (h.atVertex _ hb).2

theorem long (h : Labels G K H B s l) (g : GroupProfile G K H B s k E)
    (ho : Oriented G) (pos : 0 < E) (big : k+4 ≤ K.card) : Packing.LongContacts G K k := by
  intro a ha
  refine ⟨{l a,s (l a)},(card_insert_le _ _).trans (by simp),?_⟩
  intro b hb hn
  have ne : l a ≠ l b := by
    intro he
    rw [he] at hn
    rcases (h.atVertex _ hb).2 with e | ⟨_,e⟩
    · exact hn (mem_insert.mpr (.inl e))
    exact hn (mem_insert.mpr (.inr (mem_singleton.mpr e)))
  obtain ⟨p,hp,len⟩ := h.different g ho pos ha hb ne
  exact ⟨p,hp,by omega⟩

theorem cross (h : Labels G K H B s l) (g : GroupProfile G K H B s k E)
    (ho : Oriented G) (pos : 0 < E) : Crossings (flip G) K l (K.card-2) := by
  intro b hb
  obtain ⟨hi,he⟩ := h.atVertex b hb
  refine ⟨l b,h.base.starts hi,h.atStart hi,?_,?_⟩
  · rcases he with e | ⟨hp,e⟩
    · exact Or.inl e.symm
    right
    exact show G (l b) b from Eq.mpr (congrArg (G (l b)) e) (h.base.edge _ hp)
  intro a ha ne neq
  by_cases eq : l a = l b
  · have hm := (h.atVertex _ ha).2
    rw [eq] at hm
    obtain ⟨hp,ea⟩ := hm.resolve_left neq
    have eb : b = l b := he.resolve_right fun hc => ne (ea.trans hc.2.symm)
    obtain ⟨p,hp,len⟩ := g.back ho hp
    rw [← ea, ← eb] at hp
    exact ⟨_,hp.reverse,by rw [List.length_reverse]; omega⟩
  obtain ⟨p,hp,len⟩ := h.different g ho pos ha hb eq
  exact ⟨_,hp.reverse,by rw [List.length_reverse]; omega⟩

end Labels
end Jackson.Pruning
