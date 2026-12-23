import Jackson.DegreeGroups
import Jackson.Labels

/-! The two-sided order estimate in Definition 13 need not imply
|K| ≤ 2d. The auxiliary integer k may be raised when using the joining
lemmas. For the packing argument it will remain exactly d. -/
namespace Jackson
open Finset Pruning
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {H B K R : Finset V} {s l : V → V} {d k e F : ℕ}

theorem DegreeGroups.profile (h : DegreeGroups G K H B s d e)
    (lo : d ≤ k) (hi : k ≤ d+e) (cap : K.card ≤ 2*k)
    (gap : 3*e ≤ F) (big : 10^15*(F+1) ≤ d)
    (wide : H ≠ B → 10^15*(F+1) ≤ (H \ B).card) :
    GroupProfile G K H B s k F := by
  have := h.size
  have := h.base.size
  have := card_sdiff_add_card_eq_card h.base.paired
  refine ⟨h.base,cap,by omega,?_,?_⟩
  · intro a ha
    obtain ⟨ak,ab⟩ := mem_sdiff.mp ha
    rcases h.kind with ⟨eq,out,_⟩ | ⟨_,out,_,_,last⟩
    · subst H
      have := out a ha
      rw [capacity,ite_eq_right ab]
      omega
    by_cases ah : a ∈ H
    · have := out a (mem_sdiff.mpr ⟨ah,ab⟩)
      rw [capacity,ite_eq_left ah]
      omega
    have := last a (mem_sdiff.mpr ⟨ak,ah⟩)
    rw [capacity,ite_eq_right ah]
    omega
  rcases h.kind with ⟨eq,_,inc⟩ | ⟨ne,_,inc,head,_⟩
  · exact .inl ⟨eq,fun b hb => by have := inc b hb; omega,by omega⟩
  exact .inr ⟨wide ne, fun b hb => by have := head b hb; omega,
    fun w hw => by have := inc w hw; omega⟩

theorem GroupProfile.degreeGroups (h : GroupProfile G K H B s k F)
    (lo : d ≤ k) (hi : k ≤ d+F) : DegreeGroups G K H B s d (2*F) := by
  have := h.size
  have := h.cap
  have := h.base.size
  have := card_sdiff_add_card_eq_card h.base.paired
  refine ⟨h.base,by omega,by omega,?_⟩
  rcases h.kind with ⟨eq,inc,_⟩ | ⟨large,head,inc⟩
  · refine .inl ⟨eq,?_,fun b hb => by have := inc b hb; omega⟩
    intro a ha
    have low := h.lower ha
    have := congrArg Finset.card eq
    rw [← eq]
    omega
  refine .inr ⟨by intro eq; simp [eq] at large,?_,
    fun w hw => by have := inc w hw; omega,
    fun b hb => by have := head b hb; omega,
    fun a ha => by have := h.lower ha; omega⟩
  intro w hw
  have := h.drop_pairs (show w ∈ K \ B from
    mem_sdiff.mpr ⟨h.base.starts (mem_sdiff.mp hw).1,(mem_sdiff.mp hw).2⟩)
  omega

theorem DegreeGroups.restrict (h : DegreeGroups G K H B s d e)
    (R : Finset V) (left : H ≠ B → R.card < (H \ B).card) :
    DegreeGroups G (kept H B R s) (H \ R) (B \ R) s d (e+2*R.card) := by
  have := h.size
  have := keep_size h.base R
  have := card_sdiff_add_card_inter B R
  have := card_le_card (show B ∩ R ⊆ R from inter_subset_right)
  have := card_sdiff_add_card_inter H R
  have := card_le_card (show H ∩ R ⊆ R from inter_subset_right)
  refine ⟨keep h.base R, (card_le_card (keep_sub h.base R)).trans (h.cap.trans (by omega)),
    by omega,?_⟩
  rcases h.kind with ⟨eq,out,inc⟩ | ⟨ne,out,inc,head,last⟩
  · refine .inl ⟨by rw [eq],?_,?_⟩
    · intro a ha
      have := out a (keep_A h.base R ha)
      have step := keep_in (flip G) a (show B \ R ⊆ B from sdiff_subset)
      change (outNeighbors G B a).card + _ ≤ (outNeighbors G (B \ R) a).card + _ at step
      omega
    intro b hb
    have := inc b (mem_sdiff.mp hb).1
    have := keep_in G b (keep_A h.base R)
    have := card_sdiff_add_card_eq_card h.base.starts
    have := card_sdiff_add_card_eq_card (keep h.base R).starts
    omega
  have := left ne
  have := card_sdiff_add_card_inter (H \ B) R
  have := card_le_card (show (H \ B) ∩ R ⊆ R from inter_subset_right)
  right
  rw [keep_W]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro eq
    have z := keep_W H B R
    rw [eq,sdiff_self] at z
    have : ((H \ B) \ R).card = 0 := by rw [← z]; rfl
    omega
  · intro w hw
    have := out w (mem_sdiff.mp hw).1
    have step := keep_in (flip G) w (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
    change (outNeighbors G (H \ B) w).card + _ ≤
      (outNeighbors G ((H \ B) \ R) w).card + _ at step
    omega
  · intro w hw
    have := inc w (mem_sdiff.mp hw).1
    have := keep_in G w (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
    omega
  · intro b hb
    have := head b (mem_sdiff.mp hb).1
    have := keep_in G b (show (H \ B) \ R ⊆ H \ B from sdiff_subset)
    omega
  intro a ha
  have := last a (keep_A h.base R ha)
  have step := keep_in (flip G) a (show H \ R ⊆ H from sdiff_subset)
  change (outNeighbors G H a).card + _ ≤ (outNeighbors G (H \ R) a).card + _ at step
  omega

end Jackson
