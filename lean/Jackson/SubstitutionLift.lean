import Jackson.SubstitutionRoute

/-! Replace each visited index by a directed path. Pairwise disjointness
makes the concatenation simple. One nonsingleton block gives a strict
increase in order, and the unselected last position keeps the old end. -/

namespace Jackson.Substitution
open Finset
open scoped Classical

variable {V : Type*} {G : V → V → Prop} {S : Finset V}
  {x y : V} {p q : List V} {n k m i j : ℕ}

structure Blocks (G : V → V → Prop) (S : Finset V) (R : Array n k) where
  start : ℕ → V
  finish : ℕ → V
  leg : ℕ → List V
  valid : ∀ i < n, Path G S (start i) (finish i) (leg i)
  dis : ∀ i < n, ∀ j < n, i ≠ j → List.Disjoint (leg i) (leg j)
  connect : ∀ ⦃i j⦄, R.Arc i j → G (finish i) (start j)

namespace Blocks

variable {R : Array n k} (B : Blocks G S R)

theorem lift {r : List ℕ} (h : Path R.Arc (range n) i j r) :
    ∃ q, Path G S (B.start i) (B.finish j) q ∧
      (∀ w ∈ q, ∃ t ∈ r, w ∈ B.leg t) ∧ r.length ≤ q.length ∧
      ∀ t ∈ r, 1 < (B.leg t).length → r.length < q.length := by
  induction r generalizing i with
  | nil => exact False.elim (h.ne_nil rfl)
  | cons a r ih =>
    have he : a = i := Option.some.inj h.first
    subst i
    have ha := mem_range.mp h.start_in
    have hp := B.valid a ha
    cases r with
    | nil =>
      have he : a = j := Option.some.inj h.last
      subst j
      refine ⟨_, hp, fun w hw => ⟨a, by simp, hw⟩, hp.positive, ?_⟩
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact id
    | cons b r =>
      have ht : Path R.Arc (range n) b j (b :: r) := h.suffix (p := [a])
      obtain ⟨q, hq, cover, hlen, bigger⟩ := ih ht
      have dis : List.Disjoint (B.leg a) q := by
        intro w hw hq
        obtain ⟨t, htr, htleg⟩ := cover w hq
        exact B.dis a ha t (mem_range.mp (ht.inside _ htr))
          (fun e => (List.nodup_cons.mp h.nodup).1 (e.symm ▸ htr)) hw htleg
      have e := B.connect (List.isChain_cons_cons.mp h.chain).1
      have hpos := hp.positive
      refine ⟨_, hp.append hq e dis, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hh | hr
        · exact ⟨a, by simp, hh⟩
        · obtain ⟨t, ht, hm⟩ := cover w hr
          exact ⟨t, List.mem_cons_of_mem _ ht, hm⟩
      · rw [List.length_append, List.length_cons]
        omega
      · intro t htr hl
        rw [List.length_append, List.length_cons]
        rcases List.mem_cons.mp htr with rfl | hm
        · omega
        · have := bigger _ hm hl
          omega

theorem longer (gain : ∃ t < n, 1 < (B.leg t).length) :
    ∃ q, Path G S (B.start 0) (B.finish (n-1)) q ∧ n < q.length := by
  obtain ⟨r, hr, hall⟩ := R.route
  obtain ⟨t, ht, hgain⟩ := gain
  obtain ⟨q, hq, _, _, inc⟩ := B.lift hr
  have sub : range n ⊆ r.toFinset :=
    fun i hi => List.mem_toFinset.mpr (hall i (mem_range.mp hi))
  have := card_le_card sub
  rw [card_range, List.toFinset_card_of_nodup hr.nodup] at this
  exact ⟨q, hq, this.trans_lt (inc t (hall _ ht) hgain)⟩

end Blocks

/-- At each old vertex, a path beginning at that vertex. Vertices not
eligible for selection can be assigned singleton paths. -/
structure Detours (G : V → V → Prop) (S : Finset V) (p : List V) where
  finish : V → V
  leg : V → List V
  valid : ∀ v ∈ p, Path G S v (finish v) (leg v)
  dis : ∀ v ∈ p, ∀ w ∈ p, v ≠ w → List.Disjoint (leg v) (leg w)

namespace Detours

variable (D : Detours G S p)

def atPos (p : List V) (x : V) (i : ℕ) := p[i]?.getD x

theorem atPos_eq (hi : i < p.length) : atPos p x i = p[i] := by
  simp [atPos, List.getElem?_eq_getElem hi]

theorem atPos_mem (hi : i < p.length) : atPos p x i ∈ p := by
  rw [atPos_eq hi]
  exact List.getElem_mem hi

/-- A direct substitution may be used for a singleton path only if
the deletion rank decreases. This forces a gain on every cycle. -/
def Allowed (x : V) (rank : V → ℕ) (i j : ℕ) : Prop :=
  G (D.finish (atPos p x i)) (atPos p x (j+1)) ∧
    (1 < (D.leg (atPos p x i)).length ∨ rank (atPos p x j) < rank (atPos p x i))

theorem replace (hp : Path G S x y p) (R : Array p.length k) (rank : V → ℕ)
    (switch : ∀ i a, D.Allowed x rank (R.pos i a) (R.pos (next i) a)) :
    ∃ q, Path G S x y q ∧ p.length < q.length := by
  let v := atPos p x
  let leg := fun i => if R.blank i then [v i] else D.leg (v i)
  let finish := fun i => if R.blank i then v i else D.finish (v i)
  have old (i) (hi : i < p.length) : v i ∈ p := atPos_mem hi
  have subset (i) (hi : i < p.length) : leg i ⊆ D.leg (v i) := by
    intro w hw
    unfold leg at hw
    split at hw
    · obtain rfl := List.mem_singleton.mp hw
      exact (D.valid _ (old i hi)).start_mem
    · exact hw
  have selected (i a) : ¬ R.blank (R.pos i a) := fun h => h i a rfl
  have valid (i) (hi : i < p.length) : Path G S (v i) (finish i) (leg i) := by
    by_cases h : R.blank i
    · simpa only [finish, leg, ite_eq_left h] using Path.singleton (G := G) (hp.inside _ (old i hi))
    · simpa only [finish, leg, ite_eq_right h] using D.valid _ (old i hi)
  have dis (i) (hi : i < p.length) (j) (hj : j < p.length) (hne : i ≠ j) :
      List.Disjoint (leg i) (leg j) := by
    have hne' : v i ≠ v j := by
      unfold v
      rw [atPos_eq hi, atPos_eq hj]
      exact fun he => hne (hp.nodup.getElem_inj_iff.mp he)
    exact fun _ h h' => D.dis _ (old i hi) _ (old j hj) hne' (subset _ hi h) (subset _ hj h')
  have connect : ∀ ⦃i j⦄, R.Arc i j → G (finish i) (v j) := by
    intro i j e
    cases e with
    | step i hi free =>
      simp only [finish, ite_eq_left free, v, atPos_eq hi, atPos_eq (by omega : i < p.length)]
      exact hp.chain.getElem i hi
    | jump i a =>
      simp only [finish, ite_eq_right (selected i a)]
      exact (switch i a).1
  let B : Blocks G S R := ⟨v, finish, leg, valid, dis, connect⟩
  have gain : ∃ t < p.length, 1 < (B.leg t).length := by
    obtain ⟨i, _, low⟩ := exists_min_image univ (fun i => rank (v (R.pos i 0))) univ_nonempty
    refine ⟨R.pos i 0, Nat.lt_of_succ_lt (R.bound i 0), ?_⟩
    change 1 < (leg _).length
    rw [show leg (R.pos i 0) = D.leg (v (R.pos i 0)) from ite_eq_right (selected i 0)]
    exact (switch i 0).2.resolve_right (Nat.not_lt.mpr (low _ (mem_univ _)))
  obtain ⟨q, hq, hl⟩ := B.longer gain
  have hstart : B.start 0 = x := by simp [B, v, atPos, ← List.head?_eq_getElem?, hp.first]
  have hblank : R.blank (p.length-1) := by
    intro i a
    have := R.bound i a
    omega
  have hend : B.finish (p.length-1) = y := by
    simp [B, finish, hblank, v, atPos, ← List.getLast?_eq_getElem?, hp.last]
  rw [hstart, hend] at hq
  exact ⟨q, hq, hl⟩

end Detours
namespace Detours

variable {b : ℕ}

/-- The auxiliary graph at the selected positions. No exclusions are
needed beyond the arc test and strict rank drop for singleton paths. -/
def aux (D : Detours G S p) (s : V → V) (rank : V → ℕ) (u v : V) : Prop :=
  G (D.finish u) (s v) ∧ (1 < (D.leg u).length ∨ rank v < rank u)

theorem index_set (hp : Path G S x y p) (X : Finset V)
    (sub : ∀ v ∈ X, v ∈ p ∧ v ≠ y) :
    ∃ U : Finset ℕ, (∀ i ∈ U, i+1 < p.length) ∧
      U.image (atPos p x) = X ∧ U.card = X.card := by
  let U := (range (p.length-1)).filter (fun i => atPos p x i ∈ X)
  have bd (i) (hi : i ∈ U) : i + 1 < p.length := by
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  have he : U.image (atPos p x) = X := by
    ext z
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨h, hn⟩ := sub z hz
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      have hlt : i < p.length - 1 := by
        by_contra hlo
        have hlast := hp.last
        rw [List.getLast?_eq_getElem?, show p.length - 1 = i by omega,
          List.getElem?_eq_getElem hi] at hlast
        exact hn (Option.some.inj hlast)
      have hm := atPos_eq (x := x) hi
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hlt, hm.symm ▸ hz⟩, hm⟩
  refine ⟨U, bd, he, ?_⟩
  rw [← he, eq_comm, card_image_iff]
  intro i hi j hj h
  rw [atPos_eq (Nat.lt_of_succ_lt (bd i hi)), atPos_eq (Nat.lt_of_succ_lt (bd j hj))] at h
  exact hp.nodup.getElem_inj_iff.mp h

/-- Ordered substitutions in Lemma gr:leave. From a positive density
of allowed successors this constructs a longer path with the same ends.
The threshold depends only on the reciprocal of the density. -/
theorem ordered (b : ℕ) (hb : 0 < b) :
    ∃ M : ℕ, ∀ {V : Type*} {G : V → V → Prop} {S : Finset V} {x y : V} {p : List V},
      Path G S x y p → ∀ (D : Detours G S p) (s : V → V) (rank : V → ℕ) (X : Finset V),
      (∀ i (hi : i+1 < p.length), s p[i] = p[i+1]) →
      (∀ v ∈ X, v ∈ p ∧ v ≠ y) → M ≤ X.card →
      (∀ v ∈ X, X.card ≤ b * (outNeighbors (D.aux s rank) X v).card) →
      ∃ q, Path G S x y q ∧ p.length < q.length := by
  obtain ⟨n, M, dense⟩ := dense_grid b hb
  refine ⟨M, ?_⟩
  intro V G S x y p hp D s rank X succ sub many degree
  obtain ⟨U, bd, he, hcard⟩ := index_set hp X sub
  let index := U.orderEmbOfFin rfl
  have im : univ.image index = U := U.image_orderEmbOfFin_univ rfl
  let v (i : Fin U.card) := atPos p x (index i)
  have ve : univ.image v = X := by
    change univ.image (atPos p x ∘ index) = X
    rw [← image_image, im, he]
  have inX (i) : v i ∈ X := by rw [← ve]; exact mem_image_of_mem _ (mem_univ i)
  let R (i j : Fin U.card) := D.aux s rank (v i) (v j)
  have dense' (i) : U.card ≤ b * (univ.filter (R i)).card := by
    apply (hcard.le.trans (degree _ (inX i))).trans
    apply Nat.mul_le_mul_left
    apply le_trans _ (card_image_le (s := univ.filter (R i)) (f := v))
    apply card_le_card
    intro w hw
    obtain ⟨hw, edge⟩ := mem_outNeighbors.mp hw
    rw [← ve] at hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, edge⟩, rfl⟩
  obtain ⟨k, _, ⟨grid⟩⟩ := dense _ (hcard.symm ▸ many) R dense'
  have bound (i) : index i + 1 < p.length := bd _ (U.orderEmbOfFin_mem rfl i)
  let A : Array p.length k := {
    pos := fun i a => index (grid.pos i a)
    bound := fun _ _ => bound _
    row := fun i => index.strictMono.comp (grid.row i)
    separate := by
      intro i j h
      rcases grid.separate i j h with hl | hr
      · exact .inl fun a b => index.strictMono (hl a b)
      · exact .inr fun a b => index.strictMono (hr a b) }
  apply D.replace hp A rank
  intro i a
  obtain ⟨edge, gain⟩ := grid.edge i a
  refine ⟨?_, gain⟩
  have hj := bound (grid.pos (next i) a)
  have hs : s (v (grid.pos (next i) a)) = atPos p x (index (grid.pos (next i) a) + 1) := by
    unfold v
    rw [atPos_eq (Nat.lt_of_succ_lt hj), atPos_eq hj, succ _ hj]
  rw [hs] at edge
  exact edge

end Detours

end Jackson.Substitution
