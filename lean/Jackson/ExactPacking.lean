import Jackson.ExactPaths

/-! Section 6, with a common error for all the degree estimates.
The roots may be equal. Neither an upper bound on the order of the
graph nor an upper bound of 2k on the initial group order is assumed. -/

namespace Jackson
open Finset Pruning Packing
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S H B K X U : Finset V} {s l f : V → V} {k e M L : ℕ} {a b : V}

theorem DegreeGroups.contacts (h : DegreeGroups G K H B s k e)
    (ho : Oriented G) (hs : Strong G S) (ks : K ⊆ S)
    (roots : Roots G S k a b) (lab : Labels G K H B s l)
    (big : 10^18*(e+1) ≤ k)
    (wide : H ≠ B → 10^18*(e+1) ≤ (H \ B).card) :
    ∃ R ⊆ H, R.card ≤ 2 ∧ ∀ v ∈ kept H B R s, k ≤ (outNeighbors G S v).card := by
  have := h.size
  have := h.cap
  have g := h.profile (k := k+e) (F := 3*e+1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (fun ne => by have := wide ne; omega)
  have contact : ∀ r ∈ S, ∃ i ∈ H, ∀ v ∈ K, Short G S k r v → l v = i := by
    intro r hr
    obtain ⟨z,p,hp,_⟩ := shortest hs ks (card_pos.mp (by omega)) hr
    refine ⟨l z,(lab.atVertex z hp.target).1,?_⟩
    intro v hv short
    by_contra ne
    obtain ⟨q,hq,len⟩ := lab.different g ho (by omega) hp.target hv (Ne.symm ne)
    have bound := short _ (continue_entrance hp ks hq)
    rw [List.length_append] at bound
    omega
  obtain ⟨i,hi,first⟩ := contact a roots.first
  obtain ⟨j,hj,second⟩ := contact b roots.second
  refine ⟨{i,j},insert_subset hi (singleton_subset_iff.mpr hj),
    (card_insert_le _ _).trans (by simp),?_⟩
  intro v hv
  obtain ⟨vk,vn⟩ := (lab.mem _).mp hv
  by_contra! defic
  rcases roots.bound v (ks vk) defic with sh | sh
  · exact vn (mem_insert.mpr (.inl (first v vk sh)))
  exact vn (mem_insert.mpr (.inr (mem_singleton.mpr (second v vk sh))))

/-- Lemma 19. A packing is encoded by the predecessor of each nonstart.
Both the new assignment and its disjoint paths are returned. -/
theorem lemma19 (ho : Oriented G) (hs : Strong G S) (roots : Roots G S k a b)
    (pos : 1 ≤ M) (degree : ∀ v ∈ S, k+1 ≤ (outNeighbors G S v).card + M)
    (h : DegreeGroups G K H B s k e) (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (big : 10^18*(e+1) ≤ k)
    (wide : H ≠ B → 10^18*(e+1) ≤ (H \ B).card)
    (ku : K ⊆ U) (us : U ⊆ S) (init : Valid G H U f) (size : U.card + M ≤ 2*k) :
    ∃ z ∈ S \ U, ∃ q, Valid G H (insert z U) q ∧ ∃ P, Rows G H (insert z U) q P := by
  have := h.size
  have := h.base.size
  have := card_le_card h.base.paired
  have := card_sdiff_add_card_eq_card ku
  obtain ⟨l,lab⟩ := label_exists h.base
  have g := h.profile (k := k) (F := 3*e+1) le_rfl (by omega) (by omega)
    (by omega) (by omega) (fun ne => by have := wide ne; omega)
  have long := lab.long g ho (by omega) (by omega)
  obtain ⟨z,hz,q,hq⟩ := grow ho hs roots long pos degree full ku us init size (by omega) (by omega)
  exact ⟨z,hz,q,hq,hq.rows⟩

/-- Proposition 18. The two displayed size tests follow eventually from
the small errors and, in the mixed case, the linear number of singletons. -/
theorem proposition18 (ho : Oriented G) (hs : Strong G S) (roots : Roots G S k a b)
    (pos : 1 ≤ M) (degree : ∀ v ∈ S, k+1 ≤ (outNeighbors G S v).card + M)
    (ks : K ⊆ S) (h : DegreeGroups G K H B s k e)
    (cycles : ∀ p, Cycle G (S \ (K ∪ X)) p → p.length ≤ L)
    (big : 10^18*(e+X.card+L+M+10) ≤ k)
    (wide : H ≠ B → 10^18*(e+X.card+L+M+10) ≤ (H \ B).card) :
    ∃ p, Cycle G S p ∧ 2*k+1 ≤ p.length + M := by
  have := h.size
  have := h.cap
  obtain ⟨l,lab⟩ := label_exists h.base
  by_cases enough : 2*k+1 ≤ K.card + M
  · have g := h.profile (k := k+e) (F := 3*e+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun ne => by have := wide ne; omega)
    obtain ⟨p,⟨x,y,hp,edge⟩,len⟩ := g.circuit ho
    exact ⟨p,⟨x,y,hp.mono ks,edge⟩,by omega⟩
  obtain ⟨R,_,few,full⟩ := h.contacts ho hs ks roots lab (by omega)
    (fun ne => by have := wide ne; omega)
  let T := kept H B R s
  have sub : T ⊆ K := keep_sub h.base R
  have loss : K.card ≤ T.card + 2*R.card := keep_size h.base R
  have cap := card_le_card sub
  have gr := h.restrict R (fun ne => by have := wide ne; omega)
  let F := 10*(e+X.card+L+M+10)
  have g : GroupProfile G T (H \ R) (B \ R) s k F := by
    refine gr.profile le_rfl (by omega) ?_ (by unfold F; omega) (by unfold F; omega) ?_
    · change T.card ≤ 2*k
      omega
    intro ne
    have := wide (fun he => ne (by rw [he]))
    have := card_sdiff_add_card_inter (H \ B) R
    have := card_le_card (show (H \ B) ∩ R ⊆ R from inter_subset_right)
    rw [keep_W]
    unfold F
    omega
  have long : LongContacts G T k :=
    (lab.restrict R).long g ho (by unfold F; omega) (show k+4 ≤ T.card by omega)
  obtain ⟨c,cond,join⟩ := g.join ho (sub.trans ks)
  have ext : ∀ p, Cycle G (S \ (T ∪ (X ∪ (K \ T)))) p → p.length ≤ F := by
    have eq : T ∪ (X ∪ (K \ T)) = K ∪ X := by
      ext z
      simp only [mem_union,mem_sdiff]
      have : z ∈ T → z ∈ K := fun hz => sub hz
      tauto
    rw [eq]
    exact fun p hp => (cycles p hp).trans (by unfold F; omega)
  have := card_sdiff_add_card_eq_card sub
  have := card_union_le X (K \ T)
  obtain ⟨p,hp,len⟩ := finish ho hs roots long pos degree full (sub.trans ks) g.base
    (N := 2*k+1-M) (by omega) (show T.card ≤ _ by omega) (by unfold F; omega)
    (by unfold F; omega) (by unfold F; omega)
    (X := X ∪ (K \ T)) (by unfold F; omega) ext cond join
  exact ⟨p,hp,by omega⟩

end Jackson
