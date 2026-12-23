import Jackson.Labels
import Jackson.SearchUse

/-! Whole-group deletions for the two entrances and the final packing. -/
namespace Jackson.Pruning
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H B K J : Finset V} {s l : V → V} {k E : ℕ} {a b x : V}

theorem parents (g : GroupProfile G K H B s k E) (ha : a ∈ B) :
    5 ≤ (inNeighbors G K a).card := by
  have lower : ∀ F ⊆ K, 5 ≤ (inNeighbors G F a).card → 5 ≤ (inNeighbors G K a).card := by
    intro F sub le
    refine le.trans (card_le_card ?_)
    intro v hv
    exact mem_inNeighbors.mpr ⟨sub (mem_inNeighbors.mp hv).1,(mem_inNeighbors.mp hv).2⟩
  rcases g.kind with ⟨eq,head,large⟩ | ⟨large,head,_⟩
  · have := head a ha
    have := g.size
    have := g.base.size
    have eq' := congrArg Finset.card eq
    exact lower (K \ H) sdiff_subset (by omega)
  have := head a ha
  exact lower (H \ B) (sdiff_subset.trans g.base.starts) (by omega)

theorem Labels.outside (h : Labels G K H B s l) (g : GroupProfile G K H B s k E)
    (ha : a ∈ B) (u : V) :
    ∃ c ∈ K, l c ≠ a ∧ l c ≠ u ∧ G c a := by
  by_contra! no
  have sub : inNeighbors G K a ⊆ ({a,s a} ∪ {u,s u} : Finset V) := by
    intro v hv
    obtain ⟨hk,he⟩ := mem_inNeighbors.mp hv
    have eq : l v = a ∨ l v = u := by
      by_cases hl : l v = a
      · exact .inl hl
      exact .inr (Classical.byContradiction fun hn => no v hk hl hn he)
    have hm : v ∈ ({l v,s (l v)} : Finset V) := by
      simp only [mem_insert,mem_singleton]
      exact (h.atVertex _ hk).2.imp_right And.right
    rcases eq with eq | eq
    · exact mem_union_left _ (eq ▸ hm)
    exact mem_union_right _ (eq ▸ hm)
  have bound : ∀ y, ({y,s y} : Finset V).card ≤ 2 := fun _ =>
    (card_insert_le _ _).trans (by simp)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := parents g ha
  have := bound a
  have := bound u
  omega

theorem Labels.exits (h : Labels G K H B s l) (g : GroupProfile G K H B s k E) :
    PairExits (flip G) K l := by
  intro a ha b hb ne eq
  have ea := (h.atVertex _ ha).2
  have eb := (h.atVertex _ hb).2
  rw [← eq] at eb
  have pair : l a ∈ B ∧ (l a = a ∨ l a = b) ∧ (s (l a) = a ∨ s (l a) = b) := by
    rcases ea with ea | ⟨hb',ea⟩ <;> rcases eb with eb | ⟨hb'',eb⟩
    · exact (ne (ea.trans eb.symm)).elim
    · exact ⟨hb'',.inl ea.symm,.inr eb.symm⟩
    · exact ⟨hb',.inr eb.symm,.inl ea.symm⟩
    exact (ne (ea.trans eb.symm)).elim
  obtain ⟨c,hc,nc,_,ec⟩ := h.outside g pair.1 (l a)
  obtain ⟨d,hd,nd,dc,ed⟩ := h.outside g pair.1 (l c)
  refine ⟨?_,l a,pair.2.1,c,hc,d,hd,nc,nd,Ne.symm dc,ec,ed⟩
  intro v hv he
  have ev := (h.atVertex _ hv).2
  rw [he] at ev
  rcases ev with ev | ⟨_,ev⟩
  · exact ev.symm ▸ pair.2.1
  exact ev.symm ▸ pair.2.2

theorem Labels.one (h : Labels G K H B s l) {T} (rem : OneRemoval K T l) :
    ∃ R : Finset V, R.card ≤ 1 ∧ T = kept H B R s := by
  rcases rem.2 with rfl | ⟨a,_,del⟩
  · exact ⟨∅,by simp,by ext; rw [h.mem]; simp⟩
  refine ⟨{l a},by simp,?_⟩
  ext v
  rw [del,h.mem,mem_singleton]

theorem Labels.two (h : Labels G K H B s l) (R X : Finset V) :
    kept H B (R ∪ X.image l) s = kept (H \ R) (B \ R) (X.image l) s := by
  ext v
  rw [h.mem,(h.restrict R).mem,h.mem,mem_union]
  tauto

theorem Stable.groups (st : Stable G K H B s k E) (ho : Oriented G) (sub : K ⊆ J) :
    ∃ l, Groups G J K l k E (LinkSupply G J k E) := by
  obtain ⟨l,h⟩ := label_exists st.base
  have large := st.small
  have sz := st.bound
  have pos := st.pos
  have orig : GroupProfile G K H B s k E := by
    have eq : K = kept H B ∅ s := by ext; rw [h.mem]; simp
    simpa [← eq] using st.profile ∅ (by simp)
  refine ⟨l,sub,by omega,h.exits orig,?_⟩
  intro T rem
  obtain ⟨R,hr,rfl⟩ := h.one rem
  have size := keep_size st.base R
  have g := st.profile R (by omega)
  have hl := h.restrict R
  refine ⟨by omega,g.circuit ho,hl.cross g ho pos,hl.long g ho pos (by omega),?_⟩
  intro X hx
  have xbound : (X.image l).card ≤ 4 := card_image_le.trans hx
  have := card_union_le R (X.image l)
  have g' := st.profile (R ∪ X.image l) (by omega)
  have h' := h.restrict (R ∪ X.image l)
  have us : kept H B (R ∪ X.image l) s ⊆ kept H B R s := by
    rw [h.two]
    exact keep_sub hl.base _
  have loss : (kept H B R s).card ≤ (kept H B (R ∪ X.image l) s).card + 8 := by
    rw [h.two]
    have := keep_size hl.base (X.image l)
    omega
  obtain ⟨c,fin,join⟩ := g'.join ho ((keep_sub st.base _).trans sub)
  refine ⟨_,us,disjoint_left.mpr ?_,loss,h'.long g' ho pos (by omega),_,_,_,c,h'.base,fin,join⟩
  intro v hv hu
  exact ((h.mem _).mp hu).2 (mem_union_right _ (mem_image_of_mem l hv))

end Jackson.Pruning

namespace Jackson
theorem complete_groups : GroupCompletion := by
  refine ⟨10^140,by decide,10^140,?_⟩
  intro k hk M e tiny V dec D J input K sub H B s base cap size floor
  obtain ⟨E,he,U,us,_,_,st⟩ := Pruning.clean base input.orient floor cap size hk tiny
  obtain ⟨l,gr⟩ := st.groups input.orient (us.trans sub)
  exact ⟨E,U,l,st.small,he,gr⟩
end Jackson
