import Jackson.Keep

/-! A single error allowance covers the pruning and up to ten
further deletions of entire groups. -/
namespace Jackson.Pruning
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H B K : Finset V} {s : V → V} {k e t E M : ℕ}

structure Stable (G : V → V → Prop) (K H B : Finset V) (s : V → V) (k E : ℕ) : Prop where
  pos : 0 < E
  small : 100*E < k
  bound : 4*k + 20 ≤ 2*K.card + E
  base : Packing.Base G K H B s
  profile : ∀ R : Finset V, R.card ≤ 10 →
    GroupProfile G (kept H B R s) (H \ R) (B \ R) s k E

theorem retain (h : GroupProfile G K H B s k e) (gap : 2*e + 20 ≤ E)
    (large : 10^15*(E+1) ≤ k)
    (wide : H ≠ B → 10^15*(E+1)+10 ≤ (H \ B).card) : Stable G K H B s k E := by
  have := h.size
  refine ⟨by omega,by omega,by omega,h.base,?_⟩
  intro R hr
  have sz := keep_size h.base R
  have sub := keep_sub h.base R
  refine ⟨keep h.base R,(card_le_card sub).trans h.cap,by omega,?_,?_⟩
  · intro a ha
    have := keep_capacity h.base h.floor R a ha
    omega
  rcases h.kind with ⟨eq,heads,_⟩ | ⟨many,heads,mid⟩
  · refine Or.inl ⟨by rw [eq],?_,large⟩
    intro b hb
    have := heads b (mem_sdiff.mp hb).1
    have := keep_in G b (keep_A h.base R)
    have := card_sdiff_add_card_eq_card h.base.starts
    have := card_sdiff_add_card_eq_card (keep h.base R).starts
    have := card_le_card (show B \ R ⊆ B from sdiff_subset)
    have := card_le_card (show H \ R ⊆ H from sdiff_subset)
    omega
  · have ne : H ≠ B := by
      intro heq
      rw [heq,sdiff_self] at many
      change 10^15*(e+1) ≤ 0 at many
      omega
    have := wide ne
    have := card_sdiff_add_card_inter (H \ B) R
    have := card_le_card (show (H \ B) ∩ R ⊆ R from inter_subset_right)
    right
    rw [keep_W]
    refine ⟨by omega,?_,?_⟩
    · intro b hb
      have := heads b (mem_sdiff.mp hb).1
      have := keep_in G b (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
      omega
    · intro w hw
      have := mid w (mem_sdiff.mp hw).1
      have := keep_in G w (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
      omega

theorem prune_mixed_size (base : Packing.Base G K H B s) (ho : Oriented G)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e)
    (cap : K.card ≤ 2*k) (size : 2*k ≤ K.card + e)
    (ht : 0 < t) (et : e ≤ t) (small : 8*k*e ≤ t*t)
    (wide : 10^18*t ≤ (H \ B).card) :
    ∃ U ⊆ K, ∃ H' B', Stable G U H' B' s k (40*t) ∧
      (H \ B).card ≤ (H' \ B').card + 2*t := by
  have := card_le_card ((show H \ B ⊆ H from sdiff_subset).trans base.starts)
  obtain ⟨R,_,sz,heads,mid⟩ := singles base ho floor cap ht small
  have ks := keep_sub base R
  have kc := keep_size base R
  have := card_sdiff_add_card_inter (H \ B) R
  have := card_le_card (show (H \ B) ∩ R ⊆ R from inter_subset_right)
  refine ⟨_,ks,H \ R,B \ R,retain (e := 6*t) ?_ (by omega) (by omega)
    (fun _ => by rw [keep_W]; omega),by rw [keep_W]; omega⟩
  refine ⟨keep base R,(card_le_card ks).trans cap,by omega,?_,Or.inr ?_⟩
  · intro a ha
    have := keep_floor base floor R a ha
    have := capacity_ge G (H \ R) (B \ R) a
    omega
  rw [keep_W]
  refine ⟨by omega,?_,?_⟩
  · intro b hb
    have := heads b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
    have := keep_in G b (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
    omega
  · intro w hw
    have := mid w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
    have := keep_in G w (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
    omega

theorem prune_mixed (base : Packing.Base G K H B s) (ho : Oriented G)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e)
    (cap : K.card ≤ 2*k) (size : 2*k ≤ K.card + e)
    (ht : 0 < t) (et : e ≤ t) (small : 8*k*e ≤ t*t)
    (wide : 10^18*t ≤ (H \ B).card) :
    ∃ U ⊆ K, ∃ H' B', Stable G U H' B' s k (40*t) := by
  obtain ⟨U,sub,X,Y,st,_⟩ := prune_mixed_size base ho floor cap size ht et small wide
  exact ⟨U,sub,X,Y,st⟩

theorem prune_small_size (base : Packing.Base G K H B s)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e)
    (cap : K.card ≤ 2*k) (size : 2*k ≤ K.card + e)
    (ht : 0 < t) (et : e + 2*(H \ B).card ≤ t) (small : k*(e+2*(H \ B).card) ≤ t*t)
    (large : 10^18*t ≤ k) :
    ∃ U ⊆ K, ∃ H' B', Stable G U H' B' s k (40*t) ∧ H' = B' := by
  let R := H \ B
  have eq : H \ R = B := by
    ext x
    have := @base.paired x
    simp only [R,mem_sdiff]
    tauto
  have eq' : B \ R = B := by ext; simp [R]; tauto
  have sub := keep_sub base R
  have b := keep base R
  have sz := keep_size base R
  have f := keep_floor base floor R
  rw [eq,eq'] at b f
  obtain ⟨U,us,B',g⟩ := prune_pairs b (e := e+2*R.card)
    (fun a ha => by have := f a ha; omega) ((card_le_card sub).trans cap) (by omega)
    ht small (E := 3*t) (by unfold R; omega) (by omega)
  exact ⟨U,us.trans sub,B',B',retain g (by omega) (by omega) (fun ne => (ne rfl).elim),rfl⟩

theorem prune_small (base : Packing.Base G K H B s)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e)
    (cap : K.card ≤ 2*k) (size : 2*k ≤ K.card + e)
    (ht : 0 < t) (et : e + 2*(H \ B).card ≤ t) (small : k*(e+2*(H \ B).card) ≤ t*t)
    (large : 10^18*t ≤ k) :
    ∃ U ⊆ K, ∃ H' B', Stable G U H' B' s k (40*t) := by
  obtain ⟨U,sub,X,Y,st,_⟩ := prune_small_size base floor cap size ht et small large
  exact ⟨U,sub,X,Y,st⟩

theorem clean (base : Packing.Base G K H B s) (ho : Oriented G)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e)
    (cap : K.card ≤ 2*k) (size : 2*k ≤ K.card + e)
    (large : 10^140 ≤ k) (tiny : 10^140*(e+M) ≤ k) :
    ∃ E, M ≤ E ∧ ∃ U ⊆ K, ∃ H' B', Stable G U H' B' s k E := by
  by_cases few : 10^45*(H \ B).card ≤ k
  · let t := k / 10^20
    have h₁ : k ≤ 2*10^20*t := by unfold t; omega
    have h₂ : 2*10^20*(e+2*(H \ B).card) ≤ t := by unfold t; omega
    have h₃ : k*(e+2*(H \ B).card) ≤ t*t := by
      apply (Nat.mul_le_mul_right _ h₁).trans
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ h₂
    exact ⟨40*t,by unfold t; omega,prune_small base floor cap size (by unfold t; omega)
      (by omega) h₃ (by unfold t; omega)⟩
  · let t := k / 10^65
    have h₁ : 8*k ≤ 16*10^65*t := by unfold t; omega
    have h₂ : 16*10^65*e ≤ t := by unfold t; omega
    have h₃ : 8*k*e ≤ t*t := by
      apply (Nat.mul_le_mul_right _ h₁).trans
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ h₂
    exact ⟨40*t,by unfold t; omega,prune_mixed base ho floor cap size (by unfold t; omega)
      (by omega) h₃ (by unfold t; omega)⟩

end Jackson.Pruning
