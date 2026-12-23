import Jackson.Packing

/-! Finishing disjoint paths after growing a packing, §6.3. -/

namespace Jackson.Packing

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S K H B X A D W T U : Finset V} {k c E M N n m : ℕ}
    {x y z v u a b r₁ r₂ : V} {p q : List V} {mate : V → V}

/-- E bounds the errors and c is the number of outgoing links required
from an additional path before the loss of the few missing base paths. -/
def FinishDegrees (G : V → V → Prop) (K H B : Finset V) (k c E : ℕ) : Prop :=
  (B.card + c + 30 * E ≤ k ∧
    ∀ a ∈ K \ H, c ≤ (outNeighbors G (H \ B) a).card) ∨
  (H = B ∧ 4 * c ≤ k ∧
    (∀ a ∈ K \ H, c ≤ (outNeighbors G B a).card) ∧
    (∀ b ∈ B, (outNeighbors G (K \ H) b).card ≤ E))

/-- Disjoint paths with a per-path condition, indexed by support and count. -/
inductive Bundle (G : V → V → Prop) (S : Finset V) (ok : V → V → List V → Prop) :
    Finset V → ℕ → Prop
  | nil : Bundle G S ok ∅ 0
  | cons {x y : V} {p : List V} {T : Finset V} {n : ℕ} (hp : Path G S x y p) (good : ok x y p)
      (dis : Disjoint p.toFinset T) (rest : Bundle G S ok T n) :
      Bundle G S ok (p.toFinset ∪ T) (n + 1)

def Simple (K H B : Finset V) (x y : V) (p : List V) : Prop :=
  (x ∈ H \ B ∧ p = [x]) ∨ (x ∈ B ∧ y ∈ K \ H ∧ p = [x, y])

def targets (H B : Finset V) := if H = B then B else H \ B

def Extra (G : V → V → Prop) (H B : Finset V) (c : ℕ) (x y : V) (_ : List V) : Prop :=
  x ∈ H ∧ c ≤ (outNeighbors G (targets H B) y).card

/-- The instance of the joining lemma used in the closing argument. -/
def Join (G : V → V → Prop) (S K H B : Finset V) (c E : ℕ) : Prop :=
  ∀ (A D : Finset V) (m n : ℕ), Bundle G S (Simple K H B) A m →
    Bundle G S (Extra G H B c) D n → Disjoint A D →
    (H \ A).card ≤ 10 * E → n ≤ 5 * E →
    ∃ p, Cycle G S p ∧ A.card + D.card ≤ p.length

variable {ok : V → V → List V → Prop}

private theorem Bundle.pull (h : Bundle G S ok T n) (hx : x ∈ T) :
    ∃ (R : Finset V) (m : ℕ) (u v : V) (p : List V),
      Bundle G S ok R m ∧ Path G S u v p ∧ ok u v p ∧ x ∈ p ∧
      Disjoint p.toFinset R ∧ T = p.toFinset ∪ R := by
  induction h with
  | nil => simp at hx
  | @cons a b q T n hp good dis rest ih =>
    rcases mem_union.mp hx with mem | mem
    · exact ⟨_, _, _, _, _, rest, hp, good, List.mem_toFinset.mp mem, dis, rfl⟩
    obtain ⟨R, m, u, v, p, hr, path, prop, hit, apart, eq⟩ := ih mem
    rw [eq, disjoint_union_right] at dis
    exact ⟨_, _, _, _, _, .cons hp good dis.2 hr, path, prop, hit,
      disjoint_union_right.mpr ⟨dis.1.symm, apart⟩, by rw [eq, union_left_comm]⟩

private theorem Rows.bundle {L : V → List V} {f : V → V}
    (h : Rows G H U f L) (us : U ⊆ S) (th : T ⊆ H)
    (good : ∀ x ∈ T, ∀ y, Path G U x y (L x) → ok x y (L x)) :
    Bundle G S ok (vertices T L) T.card := by
  induction T using Finset.induction_on with
  | empty => simpa [vertices] using (Bundle.nil (G := G) (S := S) (ok := ok))
  | @insert x T fresh ih =>
    obtain ⟨xh, sub⟩ := insert_subset_iff.mp th
    obtain ⟨y, hp⟩ := h.paths x xh
    have dis : Disjoint (L x).toFinset (vertices T L) := by
      apply disjoint_left.mpr
      intro z hx hz
      obtain ⟨w, hw, zw⟩ := mem_biUnion.mp hz
      exact fresh ((h.unique x xh w (sub hw) z (List.mem_toFinset.mp hx)
        (List.mem_toFinset.mp zw)).symm ▸ hw)
    have rest := ih sub (fun z hz => good z (mem_insert_of_mem hz))
    rw [card_insert_of_notMem fresh, vertices, biUnion_insert]
    exact .cons (hp.mono us) (good x (mem_insert_self _ _) y hp) dis rest

private def Pending (H : Finset V) (x : V) (_ : V) (_ : List V) := x ∈ H

/-- A, D and W are the supports of the remaining simple rows, the additional
finished rows and the waiting rows. Each new finished row pays for at least
one unit of the initial deficit, including when a pair splits. -/
private structure State (G : V → V → Prop) (S K H B : Finset V) (c E N : ℕ)
    (A D W : Finset V) (n : ℕ) : Prop where
  simple : ∃ m, Bundle G S (Simple K H B) A m
  done : Bundle G S (Extra G H B c) D n
  pending : ∃ m, Bundle G S (Pending H) W m
  ad : Disjoint A D
  aw : Disjoint A W
  dw : Disjoint D W
  cover : K ⊆ A ∪ D ∪ W
  total : N ≤ A.card + D.card + W.card
  small : W.card ≤ 5 * E
  gain : N + n ≤ A.card + D.card + 5 * E
  missH : (H \ A).card ≤ 5 * E + n
  missK : (K \ A).card ≤ 5 * E + 2 * n

private theorem initial {L : V → List V} {f : V → V} (base : Base G K H B mate)
    (rows : Rows G H U f L) (ku : K ⊆ U) (us : U ⊆ S)
    (active : B ⊆ (U \ H).image f) (size : U.card = N) (gap : N ≤ K.card + E) :
    ∃ A W, State G S K H B c E N A ∅ W 0 := by
  let T := waiting K H B L
  let W := vertices T L
  let A := vertices (H \ T) L
  have th : T ⊆ H := filter_subset _ _
  have eq : A ∪ W = U := by
    dsimp [A, W, vertices]
    rw [← union_biUnion, sdiff_union_of_subset th]
    exact rows.support
  have dis : Disjoint A W := by
    apply disjoint_left.mpr
    intro x xa xw
    obtain ⟨u, hu, xu⟩ := mem_biUnion.mp xa
    obtain ⟨v, hv, xv⟩ := mem_biUnion.mp xw
    obtain ⟨uh, ut⟩ := mem_sdiff.mp hu
    exact ut ((rows.unique u uh v (th hv) x (List.mem_toFinset.mp xu)
      (List.mem_toFinset.mp xv)).symm ▸ hv)
  have simple : Bundle G S (Simple K H B) A (H \ T).card := by
    apply rows.bundle us sdiff_subset
    intro x hx y hp
    obtain ⟨xh, xw⟩ := mem_sdiff.mp hx
    have done : Ready K H B L x := by
      by_contra no
      exact xw (mem_filter.mpr ⟨xh, no⟩)
    rcases done with ⟨xb, h⟩ | ⟨xb, a, ak, h⟩
    · exact .inl ⟨mem_sdiff.mpr ⟨xh, xb⟩, h⟩
    have ay : a = y := by simpa [h] using hp.last
    subst a
    exact .inr ⟨xb, ak, h⟩
  have pending : Bundle G S (Pending H) W T.card :=
    rows.bundle us th (fun x hx _ _ => th hx)
  have small : W.card ≤ 5 * E := by
    have diff := card_sdiff_add_card_eq_card ku
    exact (rows.waiting_bound base active).trans (by omega)
  have missing : K \ A ⊆ W := by
    intro x hx
    obtain ⟨xk, xa⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (show x ∈ A ∪ W by rw [eq]; exact ku xk)).resolve_left xa
  have count := card_union_of_disjoint dis
  rw [eq] at count
  have km := card_le_card missing
  have hm := card_le_card (sdiff_subset_sdiff_left A base.starts)
  refine ⟨A, W, ⟨_, simple⟩, .nil, ⟨_, pending⟩, by simp, dis, by simp,
    by simpa [eq] using ku, ?_, small, ?_, by omega, by omega⟩ <;> simp only [card_empty] <;> omega

/-- Only the suffix beginning at the earliest child on the fresh segment
matters for the degree estimate. Its whole vertex set lies on a cycle. -/
private theorem suffix_bound (cycles : ∀ l, Cycle G U l → l.length ≤ E)
    (hp : Path G S u v (p ++ q)) (fresh : ∀ z ∈ q, z ∈ U) :
    (outNeighbors G q.toFinset v).card ≤ E := by
  by_cases hit : ∃ z ∈ q, G v z
  · obtain ⟨l, z, t, rfl, e, no⟩ := first_contact (G v) hit
    have path : Path G S u v ((p ++ l) ++ z :: t) := by simpa using hp
    have sub : ∀ x ∈ z :: t, x ∈ U := fun x hx => fresh x (List.mem_append_right _ hx)
    have cyc : Cycle G U (z :: t) := ⟨z, v, { path.suffix with inside := sub }, e⟩
    have contain : outNeighbors G (l ++ z :: t).toFinset v ⊆ (z :: t).toFinset := by
      intro x hx
      obtain ⟨xm, e⟩ := mem_outNeighbors.mp hx
      exact List.mem_toFinset.mpr ((List.mem_append.mp (List.mem_toFinset.mp xm)).resolve_left
        (fun h => no x h e))
    exact (card_le_card contain).trans ((List.toFinset_card_le _).trans (cycles _ cyc))
  have empty : outNeighbors G q.toFinset v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨xm, e⟩ := mem_outNeighbors.mp hx
    exact hit ⟨x, List.mem_toFinset.mp xm, e⟩
  simp [empty]

private theorem greedy (degree : ∀ v ∈ S, k + 1 ≤ (outNeighbors G S v).card + M)
    (me : M ≤ E) (xe : X.card ≤ E)
    (cycles : ∀ q, Cycle G (S \ (K ∪ X)) q → q.length ≤ E)
    (occupied : (T \ K).card ≤ 6 * E)
    (hp : Path G S u y p) (inside : p.toFinset ⊆ T) :
    ∃ v q, Path G S u v (p ++ q) ∧ Disjoint q.toFinset T ∧
      k ≤ (outNeighbors G K v).card + 9 * E := by
  let test := fun n : ℕ => ∃ v q, Path G S u v (p ++ q) ∧
    (∀ x ∈ q, x ∈ S \ (K ∪ X) ∧ x ∉ T) ∧ S.card - (p ++ q).length = n
  have ex : ∃ n, test n := ⟨_, y, [], by simpa using hp, by simp, rfl⟩
  obtain ⟨v, q, path, fresh, size⟩ := Nat.find_spec ex
  have dis : Disjoint q.toFinset T :=
    disjoint_left.mpr fun x hx => (fresh x (List.mem_toFinset.mp hx)).2
  refine ⟨v, q, path, dis, ?_⟩
  have sub : outNeighbors G S v ⊆ outNeighbors G K v ∪ (T \ K) ∪ X ∪
      outNeighbors G q.toFinset v := by
    intro x hx
    obtain ⟨xs, e⟩ := mem_outNeighbors.mp hx
    by_cases xq : x ∈ q
    · exact mem_union_right _ (mem_outNeighbors.mpr ⟨List.mem_toFinset.mpr xq, e⟩)
    apply mem_union_left
    by_cases xx : x ∈ X
    · exact mem_union_right _ xx
    apply mem_union_left
    by_cases xk : x ∈ K
    · exact mem_union_left _ (mem_outNeighbors.mpr ⟨xk, e⟩)
    apply mem_union_right
    refine mem_sdiff.mpr ⟨?_, xk⟩
    by_contra xt
    have new : x ∉ p ++ q :=
      fun h => xt (inside (List.mem_toFinset.mpr ((List.mem_append.mp h).resolve_right xq)))
    have ext : Path G S u x (p ++ (q ++ [x])) := by simpa using path.snoc xs e new
    have least := Nat.find_min' ex (show test (S.card - (p ++ (q ++ [x])).length) from by
      refine ⟨x, q ++ [x], ext, ?_, rfl⟩
      intro w hw
      rcases List.mem_append.mp hw with hm | hm
      · exact fresh w hm
      have wx := List.mem_singleton.mp hm
      subst w
      exact ⟨mem_sdiff.mpr ⟨xs, by simp [xk, xx]⟩, xt⟩)
    have bound := ext.card_bound
    simp only [List.length_append, List.length_cons, List.length_nil] at bound least size
    omega
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_union_le (outNeighbors G K v ∪ (T \ K)) X
  have h₃ := card_union_le (outNeighbors G K v) (T \ K)
  have h₄ := suffix_bound cycles path (fun x hx => (fresh x hx).1)
  have h₅ := degree v path.end_in
  omega

private theorem choose_finish (cond : FinishDegrees G K H B k c E)
    (base : Base G K H B mate) (large : 100 * E < k)
    (miss : (K \ A).card ≤ 15 * E)
    (degree : k ≤ (outNeighbors G K v).card + 9 * E) :
    c ≤ (outNeighbors G (targets H B) v).card ∨
    ((∀ a ∈ K \ H, c ≤ (outNeighbors G (targets H B) a).card) ∧
      ((∃ b ∈ A, b ∈ B ∧ G v b) ∨
       (H = B ∧ v ∉ B ∧ ∃ a ∈ A, a ∈ K \ H ∧ G v a))) := by
  by_cases hv : c ≤ (outNeighbors G (targets H B) v).card
  · exact .inl hv
  right
  rcases cond with ⟨room, out⟩ | ⟨eq, bound, out, few⟩
  · have sub : H \ B ⊆ targets H B := by
      by_cases eq : H = B <;> simp [targets, eq]
    refine ⟨fun a ha => (out a ha).trans (card_le_card ?_), .inl ?_⟩
    · intro x hx
      exact mem_outNeighbors.mpr ⟨sub (mem_outNeighbors.mp hx).1, (mem_outNeighbors.mp hx).2⟩
    by_contra none
    have contain : outNeighbors G K v ⊆
        outNeighbors G (targets H B) v ∪ (K \ H) ∪ (K \ A) := by
      intro x hx
      obtain ⟨xk, e⟩ := mem_outNeighbors.mp hx
      by_cases xa : x ∈ A
      · apply mem_union_left
        by_cases xh : x ∈ H
        · have xb : x ∉ B := fun h => none ⟨x, xa, h, e⟩
          exact mem_union_left _ (mem_outNeighbors.mpr ⟨sub (mem_sdiff.mpr ⟨xh, xb⟩), e⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨xk, xh⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨xk, xa⟩)
    have h₁ := (card_le_card contain).trans (card_union_le _ _)
    have h₂ := card_union_le (outNeighbors G (targets H B) v) (K \ H)
    have h₃ := card_sdiff_add_card_eq_card base.starts
    have h₄ := base.size
    omega
  have target : targets H B = B := by simp [targets, eq]
  rw [target] at hv ⊢
  refine ⟨out, .inr ⟨eq, ?_, ?_⟩⟩
  · intro vb
    have contain : outNeighbors G K v ⊆ outNeighbors G B v ∪ outNeighbors G (K \ H) v := by
      intro x hx
      obtain ⟨xk, e⟩ := mem_outNeighbors.mp hx
      by_cases xh : x ∈ H
      · exact mem_union_left _ (mem_outNeighbors.mpr ⟨eq ▸ xh, e⟩)
      exact mem_union_right _ (mem_outNeighbors.mpr ⟨mem_sdiff.mpr ⟨xk, xh⟩, e⟩)
    have h₁ := (card_le_card contain).trans (card_union_le _ _)
    have h₂ := few v vb
    omega
  by_contra none
  have contain : outNeighbors G K v ⊆ outNeighbors G B v ∪ (K \ A) := by
    intro x hx
    obtain ⟨xk, e⟩ := mem_outNeighbors.mp hx
    by_cases xh : x ∈ H
    · exact mem_union_left _ (mem_outNeighbors.mpr ⟨eq ▸ xh, e⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨xk,
      fun xa => none ⟨x, xa, mem_sdiff.mpr ⟨xk, xh⟩, e⟩⟩)
  have h₁ := (card_le_card contain).trans (card_union_le _ _)
  omega

/-- The portion s of an available pair that gets appended, the remaining
base A' and the (possibly empty) part R that must go back on the list. -/
private structure Attachment (G : V → V → Prop) (S K H B : Finset V) (c : ℕ)
    (A : Finset V) (u : V) (p : List V) (A' R : Finset V) (s : List V) : Prop where
  base : ∃ m, Bundle G S (Simple K H B) A' m
  path : ∃ y, Path G S u y (p ++ s) ∧ Extra G H B c u y (p ++ s)
  pending : ∀ T, Disjoint R T → (∃ m, Bundle G S (Pending H) T m) →
    ∃ m, Bundle G S (Pending H) (R ∪ T) m
  partition : A = s.toFinset ∪ R ∪ A'
  apart : Disjoint s.toFinset R
  dis : Disjoint (s.toFinset ∪ R) A'
  small : R.card ≤ 1
  gain : R.card < p.length
  missH : (H \ A').card ≤ (H \ A).card + 1
  missK : (K \ A').card ≤ (K \ A).card + 2

private theorem pair_loss {A' : Finset V} (part : A = {b, a} ∪ A') (ak : a ∈ K \ H) :
    (H \ A').card ≤ (H \ A).card + 1 ∧ (K \ A').card ≤ (K \ A).card + 2 := by
  have h : H \ A' ⊆ insert b (H \ A) := by
    intro x hx
    obtain ⟨xh, xa⟩ := mem_sdiff.mp hx
    by_cases xb : x = b
    · exact mem_insert.mpr (.inl xb)
    have ne : x ≠ a := fun e => (mem_sdiff.mp ak).2 (e ▸ xh)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨xh, by simp [part, xb, ne, xa]⟩)
  have k : K \ A' ⊆ {b, a} ∪ (K \ A) := by
    intro x hx
    obtain ⟨xk, xa⟩ := mem_sdiff.mp hx
    by_cases hit : x ∈ ({b, a} : Finset V)
    · exact mem_union_left _ hit
    exact mem_union_right _ (mem_sdiff.mpr ⟨xk, by rw [part, mem_union]; tauto⟩)
  have step := (card_le_card k).trans (card_union_le _ _)
  have bound : ({b, a} : Finset V).card ≤ 2 := card_le_two
  exact ⟨(card_le_card h).trans (card_insert_le _ _), by omega⟩

private theorem none_pending (H : Finset V) (G : V → V → Prop) (S : Finset V) :
    ∀ T, Disjoint (∅ : Finset V) T → (∃ m, Bundle G S (Pending H) T m) →
      ∃ m, Bundle G S (Pending H) (∅ ∪ T) m := by
  intro T _ h
  simpa using h

private theorem attach (cond : FinishDegrees G K H B k c E)
    (base : Base G K H B mate) (large : 100 * E < k)
    (miss : (K \ A).card ≤ 15 * E) (simple : Bundle G S (Simple K H B) A m)
    (hp : Path G S u v p) (uh : u ∈ H) (dis : Disjoint p.toFinset A)
    (degree : k ≤ (outNeighbors G K v).card + 9 * E) :
    ∃ A' R s, Attachment G S K H B c A u p A' R s := by
  rcases choose_finish cond base large miss degree with direct | ⟨out, whole | half⟩
  · refine ⟨A, ∅, [], ⟨_, simple⟩, ⟨v, by simpa using hp, uh, direct⟩,
      none_pending H G S, by simp, by simp, by simp, by simp, ?_, by omega, by omega⟩
    simpa using hp.positive
  · obtain ⟨b, ba, bb, e⟩ := whole
    obtain ⟨A', m', x, a, l, fresh, path, prop, hit, apart, eq⟩ := simple.pull ba
    rcases prop with ⟨xh, rfl⟩ | ⟨xb, ak, rfl⟩
    · exact ((mem_sdiff.mp xh).2 ((List.mem_singleton.mp hit) ▸ bb)).elim
    have bne : b ≠ a := fun t => (mem_sdiff.mp ak).2 (t ▸ base.paired bb)
    have bx : b = x := by simpa [bne] using hit
    subst x
    have loss := pair_loss (show A = {b, a} ∪ A' by simpa using eq) ak
    have separate : List.Disjoint p [b, a] := by
      intro z zp zl
      exact disjoint_left.mp dis (List.mem_toFinset.mpr zp)
        (by rw [eq]; exact mem_union_left _ (List.mem_toFinset.mpr zl))
    exact ⟨A', ∅, [b, a], ⟨_, fresh⟩, ⟨a, hp.append path e separate, uh, out a ak⟩,
      none_pending H G S, by simpa using eq, by simp, by simpa using apart, by simp,
      by simpa using hp.positive, loss.1, loss.2⟩
  obtain ⟨hb, no, a, aa, ak, e⟩ := half
  obtain ⟨A', m', b, y, l, fresh, path, prop, hit, apart, eq⟩ := simple.pull aa
  rcases prop with ⟨bh, _⟩ | ⟨bb, yk, rfl⟩
  · simp [hb] at bh
  have ane : a ≠ b := fun t => (mem_sdiff.mp ak).2 (t.symm ▸ base.paired bb)
  have ay : a = y := by simpa [ane] using hit
  subst y
  have loss := pair_loss (show A = {b, a} ∪ A' by simpa using eq) ak
  have novel : a ∉ p := fun hm => disjoint_left.mp dis (List.mem_toFinset.mpr hm) aa
  have pos : 1 < p.length := by
    have pos := hp.positive
    by_contra! h
    obtain ⟨t, eqp⟩ := List.length_eq_one_iff.mp (by omega : p.length = 1)
    have tu : t = u := by simpa [eqp] using hp.first
    have tv : t = v := by simpa [eqp] using hp.last
    exact no (by rw [← hb, ← tv, tu]; exact uh)
  have flipSet : [a].toFinset ∪ {b} = [b, a].toFinset := by
    ext w
    simp [or_comm]
  refine ⟨A', {b}, [a], ⟨_, fresh⟩, ⟨a, hp.snoc path.end_in e novel, uh, out a ak⟩,
    ?_, by rwa [flipSet], by simp [ane], by rwa [flipSet], by simp,
    by simpa using pos, loss.1, loss.2⟩
  intro T ht rest
  obtain ⟨n, h⟩ := rest
  have one := Bundle.cons (Path.singleton path.start_in)
    (show Pending H b b [b] from base.paired bb) (by simpa using ht) h
  exact ⟨_, by simpa using one⟩

private theorem State.advance {A' R : Finset V} {s : List V}
    (h : State G S K H B c E N A D W n)
    (cut : W = p.toFinset ∪ T) (pending : Bundle G S (Pending H) T m)
    (hp : Path G S u y p) (apart : Disjoint p.toFinset T)
    (fresh : Disjoint q.toFinset (A ∪ D ∪ W))
    (step : Attachment G S K H B c A u (p ++ q) A' R s) :
    State G S K H B c E N A' (((p ++ q) ++ s).toFinset ∪ D) (R ∪ T) (n + 1) := by
  have ad := h.ad
  have aw := h.aw
  have dw := h.dw
  rw [cut] at aw dw fresh
  rw [step.partition] at ad aw fresh
  simp only [disjoint_union_left, disjoint_union_right] at ad aw dw fresh
  obtain ⟨⟨sd, rd⟩, a'd⟩ := ad
  obtain ⟨⟨⟨_, rp⟩, a'p⟩, ⟨st, rt⟩, a't⟩ := aw
  obtain ⟨dp, dt⟩ := dw
  obtain ⟨⟨⟨⟨_, qr⟩, qa'⟩, qd⟩, _, qt⟩ := fresh
  obtain ⟨sa', ra'⟩ := disjoint_union_left.mp step.dis
  obtain ⟨w, path, good⟩ := step.path
  have newD : Disjoint ((p ++ q) ++ s).toFinset D := by
    simp only [List.toFinset_append, disjoint_union_left]
    exact ⟨⟨dp.symm, qd⟩, sd⟩
  have cardA := congrArg Finset.card step.partition
  rw [card_union_of_disjoint step.dis, card_union_of_disjoint step.apart] at cardA
  have cardW := congrArg Finset.card cut
  rw [card_union_of_disjoint apart, List.toFinset_card_of_nodup hp.nodup] at cardW
  have cardD := card_union_of_disjoint newD
  rw [List.toFinset_card_of_nodup path.nodup, List.length_append, List.length_append] at cardD
  have cardR := card_union_of_disjoint rt
  have size := List.toFinset_card_le s
  have less := step.gain
  rw [List.length_append] at less
  refine ⟨step.base, .cons path good newD h.done, step.pending _ rt ⟨_, pending⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.toFinset_append, disjoint_union_right]
    exact ⟨⟨⟨a'p, qa'.symm⟩, sa'.symm⟩, a'd⟩
  · exact disjoint_union_right.mpr ⟨ra'.symm, a't⟩
  · simp only [List.toFinset_append, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨⟨⟨rp.symm, qr⟩, step.apart⟩, rd.symm⟩, ⟨⟨apart, qt⟩, st⟩, dt⟩
  · intro x hx
    have mem := h.cover hx
    rw [step.partition, cut] at mem
    simp only [List.toFinset_append, mem_union] at mem ⊢
    tauto
  · have := h.total
    omega
  · have h₁ := step.small
    have h₂ := hp.positive
    have h₃ := h.small
    omega
  · have := h.gain
    omega
  · have h₁ := step.missH
    have h₂ := h.missH
    omega
  · have h₁ := step.missK
    have h₂ := h.missK
    omega

private theorem State.step (h : State G S K H B c E N A D W n)
    (base : Base G K H B mate) (cond : FinishDegrees G K H B k c E)
    (degree : ∀ v ∈ S, k + 1 ≤ (outNeighbors G S v).card + M)
    (gap : N ≤ K.card + E) (me : M ≤ E) (large : 100 * E < k)
    (xe : X.card ≤ E) (cycles : ∀ q, Cycle G (S \ (K ∪ X)) q → q.length ≤ E)
    (low : A.card + D.card < N) : ∃ A' D' W', State G S K H B c E N A' D' W' (n + 1) := by
  have total := h.total
  obtain ⟨z, zw⟩ := card_pos.mp (by omega : 0 < W.card)
  obtain ⟨_, wait⟩ := h.pending
  obtain ⟨T, m, u, y, p, rest, path, start, _, apart, eq⟩ := wait.pull zw
  have occupied : ((A ∪ D ∪ W) \ K).card ≤ 6 * E := by
    have a := card_sdiff_add_card_eq_card h.cover
    have b := card_union_le (A ∪ D) W
    have d := card_union_le A D
    have s := h.small
    omega
  have sub : p.toFinset ⊆ A ∪ D ∪ W := by
    rw [eq]
    exact fun _ hx => mem_union_right _ (mem_union_left _ hx)
  obtain ⟨v, q, big, fresh, count⟩ := greedy degree me xe cycles occupied path sub
  have sep : Disjoint (p ++ q).toFinset A := by
    have pa := h.aw.symm
    rw [eq, disjoint_union_left] at pa
    rw [List.toFinset_append, disjoint_union_left]
    exact ⟨pa.1, (disjoint_union_right.mp (disjoint_union_right.mp fresh).1).1⟩
  have miss : (K \ A).card ≤ 15 * E := by
    have gain := h.gain
    have missing := h.missK
    omega
  obtain ⟨_, simple⟩ := h.simple
  obtain ⟨A', R, s, step⟩ := attach cond base large miss simple big start sep count
  exact ⟨_, _, _, h.advance eq rest path apart fresh step⟩

/-- §6 from the supplied core and the common joining lemma. The explicit
margin simultaneously controls the two growth inequalities and the losses
while finishing the waiting paths. -/
theorem finish (orient : Oriented G) (strong : Strong G S) (roots : Roots G S k r₁ r₂)
    (long : LongContacts G K k) (pos : 1 ≤ M)
    (degree : ∀ v ∈ S, k + 1 ≤ (outNeighbors G S v).card + M)
    (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (ks : K ⊆ S) (base : Base G K H B mate)
    (target : N + M = 2 * k + 1) (le : K.card ≤ N) (gap : N ≤ K.card + E)
    (me : M ≤ E) (large : 100 * E < k) (xe : X.card ≤ E)
    (cycles : ∀ q, Cycle G (S \ (K ∪ X)) q → q.length ≤ E)
    (cond : FinishDegrees G K H B k c E) (join : Join G S K H B c E) :
    ∃ p, Cycle G S p ∧ N ≤ p.length := by
  obtain ⟨f, seed⟩ := base.seed
  have order := base.size
  have paired := card_le_card base.paired
  obtain ⟨U, ku, us, size, g, grown⟩ := grow_to orient strong roots long pos degree full
    Subset.rfl ks seed le (by omega) (by omega) (by omega)
  obtain ⟨r, valid, active⟩ := base.recover ku grown
  obtain ⟨L, rows⟩ := valid.rows
  obtain ⟨A, W, init⟩ := initial (c := c) base rows ku us active size gap
  let test := fun d : ℕ => ∃ A D W n, State G S K H B c E N A D W n ∧
    n ≤ 5 * E ∧ 5 * E - n = d
  have ex : ∃ d, test d := ⟨_, A, ∅, W, 0, init, Nat.zero_le _, rfl⟩
  obtain ⟨A', D', W', n, h, count, eq⟩ := Nat.find_spec ex
  have enough : N ≤ A'.card + D'.card := by
    by_contra! low
    have gain := h.gain
    obtain ⟨A'', D'', W'', next⟩ := h.step base cond degree gap me large xe cycles low
    have least := Nat.find_min' ex (show test (5 * E - (n + 1)) from
      ⟨_, _, _, _, next, by omega, rfl⟩)
    omega
  obtain ⟨m, simple⟩ := h.simple
  have miss := h.missH
  obtain ⟨p, hp, len⟩ := join _ _ _ _ simple h.done h.ad (by omega) count
  exact ⟨p, hp, enough.trans len⟩

end Jackson.Packing
