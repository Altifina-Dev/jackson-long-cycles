import Jackson.JoinSupply
import Jackson.Traversal
import Jackson.Finish

/-! A cycle through the additional vertices and all reserved arcs. Restricting
the outgoing arc at each reserved tail makes the unused reservations survive
any later insertion. -/

namespace Jackson.Joining

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B X R S T U Y : Finset V} {t : V → V} {r : ℕ}
    {u v w x y a b : V} {p q : List V}

def Locked (G : V → V → Prop) (R : Finset V) (t : V → V) (u v : V) : Prop :=
  G u v ∧ (u ∈ R → v = t u)

omit [DecidableEq V] in
theorem unlocked (edge : G x y) (free : x ∉ R) : Locked G R t x y :=
  ⟨edge, fun m => (free m).elim⟩

omit [DecidableEq V] in
private theorem pair_path (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (edge : G x y) :
    Path G S x y [x, y] :=
  (Path.singleton hx).snoc hy edge (by simp [Ne.symm ne])

omit [DecidableEq V] in
private theorem connect_two (hp : Path (Locked G R t) S u v p) (free : v ∉ R)
    (ha : a ∈ S) (hb : b ∈ S) (ap : a ∉ p) (bp : b ∉ p) (ne : a ≠ b)
    (ar : a ∉ R) (br : b ∉ R) (va : G v a) (ab : G a b) (bw : G b w) :
    Path (Locked G R t) S u b (p ++ [a, b]) ∧ Locked G R t b w := by
  have pair := pair_path ha hb ne (unlocked (t := t) ab ar)
  exact ⟨hp.append pair (unlocked va free) (by
    intro z zp zz
    rcases List.mem_cons.mp zz with rfl | hz
    · exact ap zp
    exact bp ((List.mem_singleton.mp hz) ▸ zp)), unlocked bw br⟩

private theorem Reserve.line (h : Reserve G B X r R t) (sub : U ⊆ R) (ne : U.Nonempty) :
    ∃ x y p, Path (Locked G R t) B x y p ∧ y ∉ R ∧
      (∀ s ∈ R, (s ∈ p ↔ s ∈ U) ∧ (t s ∈ p ↔ s ∈ U)) ∧
      (p.toFinset ∪ R ∪ R.image t).card + 2 ≤ 2 * R.card + 2 * U.card := by
  induction U using Finset.induction_on with
  | empty => simp at ne
  | @insert s U fresh ih =>
    obtain ⟨sr, ur⟩ := insert_subset_iff.mp sub
    have tr := mem_image_of_mem t sr
    have tr' := h.heads tr
    have free : t s ∉ R := fun hr => disjoint_left.mp h.apart hr tr
    have st : s ≠ t s := fun eq => free (eq ▸ sr)
    have pair := pair_path (h.tails sr) tr' st
      (show Locked G R t s (t s) from ⟨h.edges _ sr, fun _ => rfl⟩)
    have same : ∀ a ∈ R, (a ∈ [s, t s] ↔ a = s) ∧ (t a ∈ [s, t s] ↔ a = s) := by
      intro a ar
      have at' : a ≠ t s := fun eq => free (eq ▸ ar)
      have ta : t a ≠ s :=
        fun eq => disjoint_left.mp h.apart sr (eq ▸ mem_image_of_mem t ar)
      have inj : t a = t s ↔ a = s := ⟨fun eq => h.inj ar sr eq, congrArg t⟩
      simp [at', ta, inj]
    by_cases nonempty : U.Nonempty
    · obtain ⟨x, y, p, hp, yr, used, size⟩ := ih ur nonempty
      let T := p.toFinset ∪ R ∪ R.image t
      have ts : T.card ≤ 4 * (R.card + X.card) := by
        have := card_le_card ur
        dsimp [T]
        omega
      obtain ⟨a, ha, b, hb, ab, ya, edge, bs⟩ := h.connect y hp.end_in s (h.tails sr) T ts
      obtain ⟨am, ao⟩ := mem_sdiff.mp ha
      obtain ⟨bm, bo⟩ := mem_sdiff.mp hb
      simp only [T, mem_union, List.mem_toFinset, not_or] at ao bo
      obtain ⟨init, link⟩ := connect_two hp yr am bm ao.1.1 bo.1.1 ab ao.1.2 bo.1.2 ya edge bs
      have avoid : ∀ w ∈ R, w ∉ [a, b] ∧ t w ∉ [a, b] := by
        intro w wr
        have tw := mem_image_of_mem t wr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨fun eq => ao.1.2 (eq ▸ wr), fun eq => bo.1.2 (eq ▸ wr)⟩,
          fun eq => ao.2 (eq ▸ tw), fun eq => bo.2 (eq ▸ tw)⟩
      have dis : List.Disjoint (p ++ [a, b]) [s, t s] := by
        intro z hz hpair
        rcases List.mem_cons.mp hpair with rfl | hz'
        · exact fresh ((used _ sr).1.mp ((List.mem_append.mp hz).resolve_right (avoid _ sr).1))
        have eq := List.mem_singleton.mp hz'
        subst z
        exact fresh ((used _ sr).2.mp ((List.mem_append.mp hz).resolve_right (avoid _ sr).2))
      refine ⟨_, _, _, init.append pair link dis, free, ?_, ?_⟩
      · intro w wr
        simp only [List.mem_append, (same w wr).1, (same w wr).2,
          (avoid w wr).1, (avoid w wr).2, (used _ wr).1, (used _ wr).2, mem_insert]
        tauto
      have cover : (p ++ [a, b] ++ [s, t s]).toFinset ∪ R ∪ R.image t ⊆ insert a (insert b T) := by
        intro w hw
        simp only [T, mem_union, mem_insert, List.mem_toFinset, List.mem_append,
          List.mem_cons] at hw ⊢
        grind
      have large := card_le_card cover
      have inc := card_insert_le a (insert b T)
      have inc' := card_insert_le b T
      rw [card_insert_of_notMem fresh]
      change T.card + 2 ≤ _ at size
      omega
    have eq := not_nonempty_iff_eq_empty.mp nonempty
    subst U
    refine ⟨_, _, _, pair, free, by simpa using same, ?_⟩
    have bound : [s, t s].toFinset ∪ R ∪ R.image t ⊆ R ∪ R.image t := by
      intro z hz
      simp only [mem_union, List.mem_toFinset, List.mem_cons] at hz ⊢
      grind
    have step := (card_le_card bound).trans (card_union_le _ _)
    have inj := card_image_iff.mpr h.inj
    rw [card_insert_of_notMem fresh, card_empty]
    omega

private theorem Reserve.with_extras (h : Reserve G B X r R t) (dis : Disjoint B X)
    (sub : Y ⊆ X) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ p, Path (Locked G R t) (B ∪ X) x y p ∧ y ∉ R ∧
      R ⊆ p.toFinset ∧ (∀ z ∈ X, z ∈ p ↔ z ∈ Y) ∧
      (p.toFinset ∩ B).card + 2 ≤ 4 * (R.card + Y.card) := by
  induction Y using Finset.induction_on with
  | empty =>
    obtain ⟨x, y, p, hp, free, used, size⟩ := h.line Subset.rfl h.nonempty
    refine ⟨_, hp.start_in, _, hp.end_in, p, hp.mono subset_union_left, free, ?_, ?_, ?_⟩
    · exact fun z hz => List.mem_toFinset.mpr ((used _ hz).1.mpr hz)
    · intro z hz
      simp [show z ∉ p from fun zp => disjoint_left.mp dis (hp.inside _ zp) hz]
    have bound : p.toFinset ∩ B ⊆ p.toFinset ∪ R ∪ R.image t :=
      inter_subset_left.trans (subset_union_left.trans subset_union_left)
    have := card_le_card bound
    omega
  | @insert z Y zy ih =>
    obtain ⟨zx, yx⟩ := insert_subset_iff.mp sub
    obtain ⟨x, xb, y, yb, p, hp, free, covered, used, size⟩ := ih yx
    let T := p.toFinset ∩ B
    have sizeT : T.card + 2 ≤ 4 * (R.card + X.card) := by
      have := card_le_card yx
      dsimp [T]
      omega
    obtain ⟨a, ha, b, hb, ab, az, zb⟩ := h.attach z zx T (by omega)
    have inS : B ⊆ B ∪ X := subset_union_left
    have avoid : ∀ w ∈ B \ T, w ∈ B ∧ w ∉ p ∧ w ∉ R ∧ w ∉ X := by
      intro w hw
      obtain ⟨wb, no⟩ := mem_sdiff.mp hw
      exact ⟨wb, fun m => no (mem_inter.mpr ⟨List.mem_toFinset.mpr m, wb⟩),
        fun m => no (mem_inter.mpr ⟨covered m, wb⟩), disjoint_left.mp dis wb⟩
    obtain ⟨am, ap, ar, ax⟩ := avoid _ ha
    obtain ⟨bm, bp, br, bx⟩ := avoid _ hb
    have room : (insert a (insert b T)).card ≤ 4 * (R.card + X.card) := by
      have h₁ := card_insert_le a (insert b T)
      have h₂ := card_insert_le b T
      omega
    obtain ⟨l, hl, w, hw, lw, yl, edge, wa⟩ :=
      h.connect y yb a am (insert a (insert b T)) room
    have spare : ∀ j ∈ B \ insert a (insert b T), j ∈ B \ T ∧ j ≠ a ∧ j ≠ b := by
      intro j hj
      simp only [mem_sdiff, mem_insert, not_or] at hj ⊢
      tauto
    obtain ⟨lt, la, lb⟩ := spare _ hl
    obtain ⟨wt, wa', wb⟩ := spare _ hw
    obtain ⟨lm, lp, lr, lx⟩ := avoid _ lt
    obtain ⟨wm, wp, wr, wx⟩ := avoid _ wt
    obtain ⟨init, link⟩ := connect_two hp free (inS lm) (inS wm) lp wp lw lr wr yl edge wa
    have zp : z ∉ p := fun m => zy ((used _ zx).mp m)
    have zr : z ∉ R := fun m => zp (List.mem_toFinset.mp (covered m))
    have zn : z ∉ B := fun m => disjoint_left.mp dis m zx
    have az' : a ≠ z := fun eq => ax (eq.symm ▸ zx)
    have bz : b ≠ z := fun eq => bx (eq.symm ▸ zx)
    have pair := pair_path (inS am) (mem_union_right B zx) az' (unlocked (t := t) az ar)
    have triple := pair.snoc (inS bm) (unlocked zb zr) (by simp [Ne.symm ab, bz])
    have sep : List.Disjoint (p ++ [l, w]) [a, z, b] := by
      intro j hj hk
      simp at hj hk
      grind
    refine ⟨x, xb, b, bm, _, init.append triple link sep, br, ?_, ?_, ?_⟩
    · rw [List.toFinset_append, List.toFinset_append]
      exact covered.trans (subset_union_left.trans subset_union_left)
    · intro j jx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_insert, used j jx]
      grind
    have extra : (p ++ [l, w] ++ [a, z, b]).toFinset ∩ B ⊆
        {a, b, l, w} ∪ T := by
      intro j hj
      simp only [T, mem_inter, List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert,
        mem_union, mem_singleton] at hj ⊢
      grind
    have bound := (card_le_card extra).trans (card_union_le _ _)
    have four : ({a, b, l, w} : Finset V).card ≤ 4 := by
      have h₁ := card_insert_le a ({b, l, w} : Finset V)
      have h₂ := card_insert_le b ({l, w} : Finset V)
      have h₃ : ({l, w} : Finset V).card ≤ 2 := card_le_two
      omega
    change ((p ++ [l, w] ++ [a, z, b]).toFinset ∩ B).card + 2 ≤ 4 * (R.card + (insert z Y).card)
    rw [card_insert_of_notMem zy]
    change T.card + 2 ≤ _ at size
    omega

theorem Reserve.scaffold (h : Reserve G B X r R t) (dis : Disjoint B X) :
    ∃ p, Cycle (Locked G R t) (B ∪ X) p ∧ R ∪ X ⊆ p.toFinset := by
  obtain ⟨x, xb, y, yb, p, hp, free, covered, used, size⟩ := h.with_extras dis Subset.rfl
  obtain ⟨a, ha, b, hb, ne, ya, ab, bx⟩ :=
    h.connect y yb x xb (p.toFinset ∩ B) (by omega)
  have avoid : ∀ w ∈ B \ (p.toFinset ∩ B), w ∈ B ∪ X ∧ w ∉ p ∧ w ∉ R := by
    intro w hw
    obtain ⟨wb, no⟩ := mem_sdiff.mp hw
    exact ⟨mem_union_left _ wb, fun m => no (mem_inter.mpr ⟨List.mem_toFinset.mpr m, wb⟩),
      fun m => no (mem_inter.mpr ⟨covered m, wb⟩)⟩
  obtain ⟨am, ap, ar⟩ := avoid _ ha
  obtain ⟨bm, bp, br⟩ := avoid _ hb
  obtain ⟨path, link⟩ := connect_two hp free am bm ap bp ne ar br ya ab bx
  refine ⟨_, ⟨_, _, path, link⟩, ?_⟩
  rw [List.toFinset_append]
  exact (union_subset covered
    (fun z hz => List.mem_toFinset.mpr ((used _ hz).mpr hz))).trans subset_union_left

end Jackson.Joining
