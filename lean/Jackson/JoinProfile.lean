import Jackson.JoinRows
import Jackson.Profile

/-! The two alternatives in Definition 13 give the joining lemma with an
arbitrary matching and a small set of extra paths. -/

namespace Jackson

open Finset Joining Packing

variable {V : Type*} [DecidableEq V] {D : V → V → Prop}
    {K H B I X S U T A : Finset V} {s f : V → V} {k c E : ℕ} {x : V}

namespace Joining

/-- I indexes the remaining singletons and available pairs. X indexes
the additional rows. Only their endpoints enter the auxiliary graph. -/
structure Layout (D : V → V → Prop) (K H B I X : Finset V)
    (f : V → V) (c E : ℕ) : Prop where
  starts : I ⊆ H
  singles : ∀ x ∈ I, x ∉ B → f x = x
  pairs : ∀ x ∈ I, x ∈ B → f x ∈ K \ H ∧ D x (f x)
  inj : Set.InjOn f ↑I
  loss : (H \ I).card ≤ 10 * E
  few : X.card ≤ 5 * E
  apart : Disjoint I X
  extra : ∀ x ∈ X, x ∈ H ∧ c ≤ (outNeighbors D (targets H B) (f x)).card

theorem Layout.loopless (h : Layout D K H B I X f c E) (ho : Oriented D) :
    ∀ x ∈ I, ¬ Steps D f x x := by
  intro x hx edge
  change D (f x) x at edge
  by_cases xb : x ∈ B
  · exact ho (h.pairs x hx xb).2 edge
  rw [h.singles x hx xb] at edge
  exact ho edge edge

theorem incoming (D : V → V → Prop) (f : V → V) (A U : Finset V) (x : V) :
    (inNeighbors D A x).card ≤ (inNeighbors (Steps D f) U x).card + (A \ U.image f).card := by
  have contain : inNeighbors D A x ⊆
      (inNeighbors (Steps D f) U x).image f ∪ (A \ U.image f) := by
    intro a ha
    obtain ⟨aa, e⟩ := mem_inNeighbors.mp ha
    by_cases hit : a ∈ U.image f
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hit
      exact mem_union_left _ (mem_image.mpr ⟨v, mem_inNeighbors.mpr ⟨hv, e⟩, rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨aa, hit⟩)
  exact ((card_le_card contain).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right card_image_le _)

theorem outgoing (D : V → V → Prop) (f : V → V) (x : V) (A U : Finset V) :
    (outNeighbors D A (f x)).card ≤
      (outNeighbors (Steps D f) U x).card + (A \ U).card := by
  have sub : outNeighbors D A (f x) ⊆ outNeighbors (Steps D f) U x ∪ (A \ U) := by
    intro z hz
    obtain ⟨za, e⟩ := mem_outNeighbors.mp hz
    by_cases zu : z ∈ U
    · exact mem_union_left _ (mem_outNeighbors.mpr ⟨zu, e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨za, zu⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

end Joining

namespace GroupProfile

theorem drop_pairs (h : GroupProfile D K H B s k E) (hx : x ∈ K \ B) :
    k ≤ (outNeighbors D (H \ B) x).card + B.card + E := by
  have contain : outNeighbors D H x ⊆ outNeighbors D (H \ B) x ∪ B := by
    intro z hz
    obtain ⟨zh, e⟩ := mem_outNeighbors.mp hz
    by_cases zb : z ∈ B
    · exact mem_union_right _ zb
    exact mem_union_left _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨zh, zb⟩, e⟩)
  have step := (card_le_card contain).trans (card_union_le _ _)
  have floor := h.floor x hx
  unfold capacity at floor
  split at floor <;> omega

theorem lower (h : GroupProfile D K H B s k E) (hx : x ∈ K \ H) :
    k ≤ (outNeighbors D H x).card + E :=
  by simpa [capacity, (mem_sdiff.mp hx).2] using
    h.floor x (sdiff_subset_sdiff_right _ h.base.paired hx)

def threshold (H B : Finset V) (k : ℕ) := if H = B then k / 4 else (H \ B).card / 6

theorem finishDegrees (h : GroupProfile D K H B s k E) (ho : Oriented D) :
    FinishDegrees D K H B k (threshold H B k) E := by
  have cap := h.cap
  have size := h.base.size
  have count := card_sdiff_add_card_eq_card h.base.paired
  rcases h.kind with ⟨eq, incoming, large⟩ | ⟨large, _, _⟩
  · rw [threshold, ite_eq_left eq]
    refine .inr ⟨eq, by omega, ?_, ?_⟩
    · intro a ha
      have low := h.lower ha
      rw [← eq]
      omega
    intro b hb
    have dis : Disjoint (outNeighbors D (K \ H) b) (inNeighbors D (K \ H) b) :=
      disjoint_left.mpr fun _ hy hz => ho (mem_outNeighbors.mp hy).2 (mem_inNeighbors.mp hz).2
    have sub : outNeighbors D (K \ H) b ∪ inNeighbors D (K \ H) b ⊆ K \ H :=
      union_subset (fun _ hx => (mem_outNeighbors.mp hx).1) (fun _ hx => (mem_inNeighbors.mp hx).1)
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis] at bound
    have a := incoming b hb
    have d := card_sdiff_add_card_eq_card h.base.starts
    omega
  have ne : H ≠ B := by
    intro eq
    simp [eq] at large
  rw [threshold, ite_eq_right ne]
  refine .inl ⟨by omega, ?_⟩
  intro a ha
  have low := h.drop_pairs (sdiff_subset_sdiff_right _ h.base.paired ha)
  omega

private theorem all_pairs (h : GroupProfile D K H B s k E) (ho : Oriented D)
    (lay : Layout D K H B I X f (threshold H B k) E)
    (eq : H = B) (inc : ∀ b ∈ B, B.card ≤ (inNeighbors D (K \ H) b).card + E)
    (large : 10^15 * (E + 1) ≤ k) :
    Span (Steps D f) (I ∪ X) := by
  subst B
  have size := h.base.size
  have cap := h.cap
  have low := h.size
  have hi := card_sdiff_add_card_eq_card lay.starts
  have ka := card_sdiff_add_card_eq_card h.base.starts
  have loss := lay.loss
  have few := lay.few
  have sub : I.image f ⊆ K \ H := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact (lay.pairs x hx (lay.starts hx)).1
  have img := card_sdiff_add_card_eq_card sub
  rw [card_image_iff.mpr lay.inj] at img
  have ineq : ∀ x ∈ H, I.card ≤ (inNeighbors (Steps D f) I x).card + 11 * E := by
    intro x hx
    have a := incoming D f (K \ H) I x
    have b := inc x hx
    omega
  have out : ∀ x ∈ I, I.card ≤ (outNeighbors (Steps D f) I x).card + 11 * E := by
    intro x hx
    have a := h.lower (lay.pairs x hx (lay.starts hx)).1
    have b := outgoing D f x H I
    omega
  have dense : Dense (Steps D f) I (11 * E) := by
    refine ⟨lay.loopless ho, ?_, ?_, .inr out⟩
    · intro x hx
      have := out x hx
      omega
    · intro x hx
      have := ineq x (lay.starts hx)
      omega
  apply dense.span lay.apart (by omega)
  intro x hx
  obtain ⟨xh, send⟩ := lay.extra x hx
  simp only [threshold, targets, ↓reduceIte] at send
  have a := ineq x xh
  have b := outgoing D f x H I
  constructor <;> omega

private theorem with_singles (h : GroupProfile D K H B s k E) (ho : Oriented D)
    (lay : Layout D K H B I X f (threshold H B k) E)
    (large : 10^15 * (E + 1) ≤ (H \ B).card)
    (incB : ∀ b ∈ B, (H \ B).card ≤ (inNeighbors D (H \ B) b).card + E)
    (incW : ∀ w ∈ H \ B, (H \ B).card ≤ 2 * (inNeighbors D (H \ B) w).card + E) :
    Span (Steps D f) (I ∪ X) := by
  let W := H \ B
  let U := I \ B
  let P := I ∩ B
  let T := U ∪ X
  have neq : H ≠ B := by intro eq; simp [eq] at large
  have uw : U ⊆ W := sdiff_subset_sdiff_left _ lay.starts
  have ui : U ⊆ I := sdiff_subset
  have pb : P ⊆ B := inter_subset_right
  have pi : P ⊆ I := inter_subset_left
  have img : U.image f = U := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      rw [lay.singles x (ui hx) (mem_sdiff.mp hx).2]
      exact hx
    intro hz
    exact mem_image.mpr ⟨z, hz, lay.singles z (ui hz) (mem_sdiff.mp hz).2⟩
  have miss : (W \ U).card ≤ 10 * E := by
    refine (card_le_card ?_).trans lay.loss
    intro z hz
    obtain ⟨zw, zu⟩ := mem_sdiff.mp hz
    obtain ⟨zh, zb⟩ := mem_sdiff.mp zw
    exact mem_sdiff.mpr ⟨zh, fun m => zu (mem_sdiff.mpr ⟨m, zb⟩)⟩
  have count := card_sdiff_add_card_eq_card uw
  have countW : W.card + B.card = H.card := card_sdiff_add_card_eq_card h.base.paired
  have cap := h.cap
  have size := h.base.size
  have loss := lay.loss
  have few := lay.few
  change 10^15 * (E + 1) ≤ W.card at large
  have ineq : ∀ x ∈ H, W.card ≤ 2 * (inNeighbors (Steps D f) U x).card + 22 * E := by
    intro x xh
    have a := incoming D f W U x
    rw [img] at a
    by_cases xb : x ∈ B
    · have b : W.card ≤ (inNeighbors D W x).card + E := incB x xb
      omega
    have b : W.card ≤ 2 * (inNeighbors D W x).card + E := incW x (mem_sdiff.mpr ⟨xh, xb⟩)
    omega
  have dense : Dense (Steps D f) U (11 * E) := by
    refine ⟨fun x hx => lay.loopless ho x (ui hx), ?_, ?_, .inl ?_⟩
    · intro x hx
      have xh := lay.starts (ui hx)
      have xb := (mem_sdiff.mp hx).2
      have a : k ≤ (outNeighbors D W x).card + B.card + E :=
        h.drop_pairs (mem_sdiff.mpr ⟨h.base.starts xh, xb⟩)
      have b := outgoing D f x W U
      rw [lay.singles _ (ui hx) xb] at b
      omega
    · intro x hx
      have := ineq x (lay.starts (ui hx))
      omega
    · intro x hx y hy e e'
      simp only [Steps, lay.singles x (ui hx) (mem_sdiff.mp hx).2,
        lay.singles y (ui hy) (mem_sdiff.mp hy).2] at e e'
      exact ho e e'
  have cyc : Span (Steps D f) T := by
    apply dense.span (Disjoint.mono_left ui lay.apart) (by omega)
    intro x hx
    obtain ⟨xh, send⟩ := lay.extra x hx
    rw [threshold, targets, ite_eq_right neq, ite_eq_right neq] at send
    change W.card / 6 ≤ (outNeighbors D W (f x)).card at send
    have a := ineq x xh
    have b := outgoing D f x W U
    constructor <;> omega
  have dis : Disjoint P T := disjoint_union_right.mpr
    ⟨disjoint_left.mpr fun _ hp hu => (mem_sdiff.mp hu).2 (pb hp), Disjoint.mono_left pi lay.apart⟩
  have parts : P ∪ T = I ∪ X := by
    dsimp [T, U, P]
    rw [← union_assoc, union_comm (I ∩ B), sdiff_union_inter]
  rw [← parts]
  apply cyc.insert_pairs dis
  intro a ha b hb
  have a₁ := incoming D f W U a
  rw [img] at a₁
  have a₂ : W.card ≤ (inNeighbors D W a).card + E := incB _ (pb ha)
  have a₃ : (inNeighbors (Steps D f) U a).card ≤ (inNeighbors (Steps D f) T a).card := by
    apply card_le_card
    intro z hz
    exact mem_inNeighbors.mpr ⟨mem_union_left _ (mem_inNeighbors.mp hz).1, (mem_inNeighbors.mp hz).2⟩
  have b₁ := h.lower (lay.pairs b (pi hb) (pb hb)).1
  have b₂ := outgoing D f b H I
  have sub : outNeighbors (Steps D f) I b ⊆
      outNeighbors (Steps D f) T b ∪ outNeighbors (Steps D f) P b := by
    intro z hz
    obtain ⟨zi, edge⟩ := mem_outNeighbors.mp hz
    by_cases zb : z ∈ B
    · exact mem_union_right _ (mem_outNeighbors.mpr ⟨mem_inter.mpr ⟨zi, zb⟩, edge⟩)
    exact mem_union_left _ (mem_outNeighbors.mpr
      ⟨mem_union_left _ (mem_sdiff.mpr ⟨zi, zb⟩), edge⟩)
  have b₃ := (card_le_card sub).trans (card_union_le _ _)
  have tc : T.card ≤ U.card + X.card := card_union_le _ _
  have pc := card_le_card pb
  omega

/-- The auxiliary graph has a spanning cycle for any permitted matching. -/
theorem span (h : GroupProfile D K H B s k E) (ho : Oriented D)
    (lay : Layout D K H B I X f (threshold H B k) E) :
    Span (Steps D f) (I ∪ X) := by
  rcases h.kind with ⟨eq, inc, large⟩ | ⟨large, incB, incW⟩
  · exact h.all_pairs ho lay eq inc large
  · exact h.with_singles ho lay large incB incW

/-- The joining conclusion needed for §6. The simple rows can use any
matching, and the extra rows have no restriction on their order. -/
theorem join (h : GroupProfile D K H B s k E) (ho : Oriented D) (_sub : K ⊆ S) :
    ∃ c, FinishDegrees D K H B k c E ∧ Join D S K H B c E := by
  refine ⟨_, h.finishDegrees ho, ?_⟩
  intro A Q m n simple extra dis loss few
  obtain ⟨asub, I, L, f, base, _, shape⟩ := Family.from_bundle simple
  obtain ⟨qsub, X, M, g, added, nx, ends⟩ := Family.from_bundle extra
  obtain ⟨apart, N, e, family, left, right⟩ := base.combine added dis
  have starts : I ⊆ H := by
    intro x hx
    rcases shape x hx with ⟨sing, _⟩ | ⟨pair, _⟩
    · exact (mem_sdiff.mp sing).1
    exact h.base.paired pair
  have missed : H \ I ⊆ H \ A := by
    intro x hx
    obtain ⟨xh, xi⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨xh, ?_⟩
    intro xa
    obtain ⟨y, yi, mem⟩ := base.cover _ xa
    have ne : x ≠ y := fun eq => xi (eq.symm ▸ yi)
    rcases shape y yi with ⟨_, eq⟩ | ⟨_, ak, eq⟩
    · simp [eq, ne] at mem
    have eq' : x = f y := by simpa [eq, ne] using mem
    exact (mem_sdiff.mp ak).2 (eq' ▸ xh)
  have layout : Layout D K H B I X e (threshold H B k) E := by
    refine ⟨starts, ?_, ?_, family.inj.mono (show (I : Set V) ⊆ ↑(I ∪ X) from subset_union_left),
      (card_le_card missed).trans loss, by omega, apart, ?_⟩
    · intro x hx xb
      rw [(left _ hx).2]
      rcases shape x hx with ⟨_, eq⟩ | ⟨b, _⟩
      · exact Eq.symm (by simpa [eq] using (base.paths x hx).last)
      exact (xb b).elim
    · intro x hx xb
      rw [(left _ hx).2]
      rcases shape x hx with ⟨sing, _⟩ | ⟨_, ak, eq⟩
      · exact ((mem_sdiff.mp sing).2 xb).elim
      have chain := (base.paths x hx).chain
      rw [eq] at chain
      exact ⟨ak, (List.isChain_cons_cons.mp chain).1⟩
    · intro x hx
      rw [(right _ hx).2]
      exact ends x hx
  obtain ⟨p, hp, eq⟩ := family.cycle (h.span ho layout) (union_subset asub qsub)
  rw [card_union_of_disjoint dis] at eq
  exact ⟨p, hp, eq.le⟩

end GroupProfile
end Jackson
