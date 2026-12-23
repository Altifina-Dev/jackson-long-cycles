import Jackson.Pruning

/-! Removing starts always removes their entire groups. This operation
is used both to trim the initial degree errors and to discard contacts. -/

namespace Jackson.Pruning
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H B K W A R : Finset V} {s : V → V} {k e t : ℕ}

def kept (H B R : Finset V) (s : V → V) := (H \ R) ∪ (B \ R).image s

theorem keep (base : Packing.Base G K H B s) (R : Finset V) :
    Packing.Base G (kept H B R s) (H \ R) (B \ R) s := by
  refine ⟨subset_union_left, sdiff_subset_sdiff_left _ base.paired, ?_,
    base.inj.mono (show (↑(B \ R) : Set V) ⊆ ↑B from fun _ hm => (mem_sdiff.mp hm).1),
    fun _ hb => base.edge _ (mem_sdiff.mp hb).1⟩
  ext x
  constructor
  · intro hx
    refine mem_sdiff.mpr ⟨mem_union_right _ hx,?_⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact fun h => (mem_sdiff.mp (base.partner (mem_sdiff.mp hv).1)).2 (mem_sdiff.mp h).1
  · intro hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hx).resolve_left hn

theorem keep_sub (base : Packing.Base G K H B s) (R : Finset V) :
    kept H B R s ⊆ K := by
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact base.starts (mem_sdiff.mp hx).1
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact (mem_sdiff.mp (base.partner (mem_sdiff.mp hb).1)).1

theorem keep_size (base : Packing.Base G K H B s) (R : Finset V) :
    K.card ≤ (kept H B R s).card + 2*R.card := by
  have := base.size
  have := (keep base R).size
  have := card_sdiff_add_card_inter B R
  have := card_sdiff_add_card_inter H R
  have := card_le_card (show B ∩ R ⊆ R from inter_subset_right)
  have := card_le_card (show H ∩ R ⊆ R from inter_subset_right)
  omega

theorem keep_A (base : Packing.Base G K H B s) (R : Finset V) :
    kept H B R s \ (H \ R) ⊆ K \ H := by
  rw [← (keep base R).mates, ← base.mates]
  exact image_mono _ sdiff_subset

theorem keep_W (H B R : Finset V) :
    (H \ R) \ (B \ R) = (H \ B) \ R := by
  ext
  simp only [mem_sdiff]
  tauto

theorem keep_floor (base : Packing.Base G K H B s)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G H a).card + e) (R : Finset V) :
    ∀ a ∈ kept H B R s \ (B \ R), k ≤ (outNeighbors G (H \ R) a).card + e + R.card := by
  intro a ha
  obtain ⟨hak,han⟩ := mem_sdiff.mp ha
  have ab : a ∉ B := by
    intro hb
    have hh := base.paired hb
    rcases mem_union.mp hak with left | right
    · exact han (mem_sdiff.mpr ⟨hb,(mem_sdiff.mp left).2⟩)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp right
    exact (mem_sdiff.mp (base.partner (mem_sdiff.mp hv).1)).2 hh
  have := floor a (mem_sdiff.mpr ⟨keep_sub base R hak,ab⟩)
  have := Successors.restrict_degree G a H (H \ R)
  have sub : H \ (H \ R) ⊆ R := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun h => hn (mem_sdiff.mpr ⟨hx,h⟩)
  have := card_le_card sub
  omega

theorem keep_in (G : V → V → Prop) (a : V) (sub : A ⊆ W) :
    (inNeighbors G W a).card + A.card ≤ (inNeighbors G A a).card + W.card := by
  have hh : (inNeighbors G W a).card ≤ (inNeighbors G A a).card + (W \ A).card :=
    Successors.restrict_degree (flip G) a W A
  have := card_sdiff_add_card_eq_card sub
  omega

theorem keep_capacity (base : Packing.Base G K H B s)
    (floor : ∀ a ∈ K \ B, k ≤ capacity G H B a + e) (R : Finset V) :
    ∀ a ∈ kept H B R s \ (B \ R),
      k ≤ capacity G (H \ R) (B \ R) a + e + 2*R.card := by
  intro a ha
  obtain ⟨hak,han⟩ := mem_sdiff.mp ha
  have haK := keep_sub base R hak
  by_cases hm : a ∈ H \ R
  · obtain ⟨hh,hn⟩ := mem_sdiff.mp hm
    have old := floor a (mem_sdiff.mpr ⟨haK,fun ab => han (mem_sdiff.mpr ⟨ab,hn⟩)⟩)
    rw [capacity,ite_eq_left hh] at old
    rw [capacity,ite_eq_left hm,keep_W]
    have := keep_in (flip G) a (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
    change (outNeighbors G (H \ B) a).card + _ ≤
      (outNeighbors G ((H \ B) \ R) a).card + _ at this
    have := card_sdiff_add_card_inter B R
    have := card_sdiff_add_card_inter (H \ B) R
    have := card_le_card (show B ∩ R ⊆ R from inter_subset_right)
    have := card_le_card (show (H \ B) ∩ R ⊆ R from inter_subset_right)
    omega
  have hn := (mem_sdiff.mp (keep_A base R (mem_sdiff.mpr ⟨hak,hm⟩))).2
  have old := floor a (mem_sdiff.mpr ⟨haK,fun ab => hn (base.paired ab)⟩)
  rw [capacity,ite_eq_right hn] at old
  rw [capacity,ite_eq_right hm]
  have := keep_in (flip G) a (show H \ R ⊆ H from sdiff_subset)
  change (outNeighbors G H a).card + _ ≤ (outNeighbors G (H \ R) a).card + _ at this
  have := card_sdiff_add_card_inter H R
  have := card_le_card (show H ∩ R ⊆ R from inter_subset_right)
  omega

theorem pair_only (base : Packing.Base G K B B s)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G B a).card + e)
    (cap : K.card ≤ 2*k) (ht : 0 < t) (small : k*e ≤ t*t) :
    ∃ R ⊆ B, R.card ≤ t ∧ ∀ b ∈ B, b ∉ R →
      B.card ≤ (inNeighbors G (K \ B) b).card + t := by
  have sz := base.size
  have ab : (K \ B).card = B.card := by
    have := card_sdiff_add_card_eq_card base.starts
    omega
  suffices hh : ∃ R ⊆ B, R.card ≤ t ∧ ∀ b ∈ B, b ∉ R →
      (K \ B).card ≤ (inNeighbors G (K \ B) b).card + t by rwa [ab] at hh
  apply missing_heads (K \ B) B ht (e := e)
  · exact (Nat.mul_le_mul_right _ (by omega : (K \ B).card ≤ k)).trans small
  · have total := sum_le_sum floor
    simp only [sum_add_distrib, ← Joining.links_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at total
    exact (Nat.mul_le_mul_left _ (by omega : B.card ≤ k)).trans total

/-- Produce a uniform profile in the all-pair case. -/
theorem prune_pairs (base : Packing.Base G K B B s)
    (floor : ∀ a ∈ K \ B, k ≤ (outNeighbors G B a).card + e)
    (cap : K.card ≤ 2*k) (size : 2*k ≤ K.card + e)
    (ht : 0 < t) (small : k*e ≤ t*t) {E : ℕ} (he : e + 2*t ≤ E)
    (large : 10^15*(E+1) ≤ k) :
    ∃ U ⊆ K, ∃ B', GroupProfile G U B' B' s k E := by
  obtain ⟨R,_,sz,good⟩ := pair_only base floor cap ht small
  have ks := keep_sub base R
  have sub := keep_A base R
  have kc := keep_size base R
  have ksz := card_le_card ks
  have base' := keep base R
  refine ⟨_,ks,B \ R,base',ksz.trans cap,by omega,?_,Or.inl ⟨rfl,?_,large⟩⟩
  · intro a ha
    have := keep_floor base floor R a ha
    have := capacity_ge G (B \ R) (B \ R) a
    omega
  · intro b hb
    have := good b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2
    have := keep_in G b sub
    have := card_sdiff_add_card_eq_card base.starts
    have := card_sdiff_add_card_eq_card base'.starts
    have := base.size
    have := base'.size
    have := card_sdiff_add_card_inter B R
    have := card_le_card (show B ∩ R ⊆ R from inter_subset_right)
    omega

end Jackson.Pruning
