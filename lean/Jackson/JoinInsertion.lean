import Jackson.JoinCore

/-! Covering the unused base vertices and replacing reserved arcs. -/

namespace Jackson.Joining

open Finset Packing
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B X R S T U Y : Finset V} {t : V → V} {r n : ℕ}
    {u v w x y a b s : V} {p q : List V}

/-- Insertion into a directed path in which every vertex is adjacent to x.
The first vertex is either unchanged or x, which permits the induction. -/
private theorem chain_insert (chain : p.IsChain G) (nd : p.Nodup) (fresh : x ∉ p)
    (adj : ∀ y ∈ p, G x y ∨ G y x) :
    ∃ q : List V, q.IsChain G ∧ q.Nodup ∧ q.toFinset = insert x p.toFinset ∧
      ∀ a ∈ q.head?, a = x ∨ a ∈ p.head? := by
  induction p with
  | nil => exact ⟨[x], .singleton _, by simp, by simp, by simp⟩
  | cons y p ih =>
    by_cases xy : G x y
    · exact ⟨x :: y :: p, List.isChain_cons_cons.mpr ⟨xy, chain⟩,
        List.nodup_cons.mpr ⟨fresh, nd⟩, by simp, by simp⟩
    have yx := (adj y (List.mem_cons_self)).resolve_left xy
    obtain ⟨yp, nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨ne, xp⟩ : x ≠ y ∧ x ∉ p := by simpa using fresh
    have cp := List.isChain_cons.mp chain
    obtain ⟨q, ch, nq, eq, head⟩ := ih cp.2 nd' xp (fun z hz => adj z (.tail _ hz))
    have yq : y ∉ q := by
      intro h
      have mem := List.mem_toFinset.mpr h
      rw [eq] at mem
      exact yp (List.mem_toFinset.mp ((mem_insert.mp mem).resolve_left (Ne.symm ne)))
    refine ⟨y :: q, List.isChain_cons.mpr ⟨?_, ch⟩, List.nodup_cons.mpr ⟨yq, nq⟩,
      by simp [eq, insert_comm], by simp⟩
    intro a ha
    rcases head a ha with rfl | hm
    · exact yx
    exact cp.1 a hm

private theorem path_insert (hp : Path G B u v p) (xb : x ∈ B) (fresh : x ∉ p)
    (adj : ∀ y ∈ p, G x y ∨ G y x) :
    ∃ a b q, Path G B a b q ∧ q.toFinset = insert x p.toFinset := by
  obtain ⟨q, ch, nd, eq, _⟩ := chain_insert hp.chain hp.nodup fresh adj
  have ne : q ≠ [] := by
    intro h
    have : x ∈ q.toFinset := eq ▸ mem_insert_self _ _
    simp [h] at this
  refine ⟨q.head ne, q.getLast ne, q, ⟨nd, ch, ?_, List.head?_eq_some_head ne,
    List.getLast?_eq_some_getLast ne⟩, eq⟩
  intro y hy
  have mem := List.mem_toFinset.mpr hy
  rw [eq] at mem
  rcases mem_insert.mp mem with rfl | hm
  · exact xb
  exact hp.inside y (List.mem_toFinset.mp hm)

private def AnyRow (_ _ : V) (_ : List V) : Prop := True

private theorem try_insert (cover : Bundle G B AnyRow U n) (xb : x ∈ B) (fresh : x ∉ U) :
    Bundle G B AnyRow (insert x U) n ∨
      n ≤ (U.filter (fun y => ¬ G x y ∧ ¬ G y x)).card := by
  induction cover with
  | nil => exact .inr (Nat.zero_le _)
  | @cons u v p T m hp _ dis rest ih =>
    have xp : x ∉ p := fun h => fresh (mem_union_left _ (List.mem_toFinset.mpr h))
    have xt : x ∉ T := fun h => fresh (mem_union_right _ h)
    rcases ih xt with pass | fail
    · left
      rw [← union_insert]
      exact .cons hp trivial (disjoint_insert_right.mpr ⟨by simpa using xp, dis⟩) pass
    by_cases adj : ∀ y ∈ p, G x y ∨ G y x
    · left
      obtain ⟨a, b, q, hq, eq⟩ := path_insert hp xb xp adj
      rw [← insert_union, ← eq]
      exact .cons hq trivial (by rw [eq]; exact disjoint_insert_left.mpr ⟨xt, dis⟩) rest
    right
    push Not at adj
    obtain ⟨y, yp, xy, yx⟩ := adj
    let bad := fun z => ¬ G x z ∧ ¬ G z x
    have yt := disjoint_left.mp dis (List.mem_toFinset.mpr yp)
    have no : y ∉ T.filter bad := fun h => yt (mem_filter.mp h).1
    have sub : insert y (T.filter bad) ⊆ (p.toFinset ∪ T).filter bad := by
      apply insert_subset_iff.mpr
      exact ⟨mem_filter.mpr ⟨mem_union_left _ (List.mem_toFinset.mpr yp), xy, yx⟩,
        filter_subset_filter _ subset_union_right⟩
    have step := card_le_card sub
    rw [card_insert_of_notMem no] at step
    exact le_trans (Nat.succ_le_succ fail) step

/-- The greedy cover does not require a separate colouring. A failed
insertion gives one distinct nonneighbour on every existing row. -/
private theorem path_cover (noLoops : ∀ x ∈ B, ¬ G x x)
    (missing : ∀ x ∈ B, (B.filter (fun y => ¬ G x y ∧ ¬ G y x)).card ≤ r + 1)
    (sub : U ⊆ B) : ∃ n ≤ r + 1, Bundle G B AnyRow U n := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, Nat.zero_le _, .nil⟩
  | @insert x U fresh ih =>
    obtain ⟨xb, ub⟩ := insert_subset_iff.mp sub
    obtain ⟨n, le, cover⟩ := ih ub
    rcases try_insert cover xb fresh with h | h
    · exact ⟨n, le, h⟩
    let bad := fun y => ¬ G x y ∧ ¬ G y x
    have small : insert x (U.filter bad) ⊆ B.filter bad :=
      insert_subset_iff.mpr ⟨mem_filter.mpr ⟨xb, noLoops x xb, noLoops x xb⟩,
        filter_subset_filter _ ub⟩
    have no : x ∉ U.filter bad := fun hm => fresh (mem_filter.mp hm).1
    have count := (card_le_card small).trans (missing x xb)
    rw [card_insert_of_notMem no] at count
    have row := Bundle.cons (Path.singleton xb) (show AnyRow x x [x] from trivial)
      (by simp [fresh]) cover
    exact ⟨_, (Nat.succ_le_succ h).trans count, by simpa using row⟩

/-- An exact spanning cycle. -/
def Span (G : V → V → Prop) (T : Finset V) : Prop :=
  ∃ p, Cycle G T p ∧ p.toFinset = T

theorem Span.relax {F : V → V → Prop} (h : Span G T)
    (imp : ∀ ⦃x y⦄, G x y → F x y) : Span F T := by
  obtain ⟨p, ⟨x, y, hp, e⟩, eq⟩ := h
  exact ⟨p, ⟨x, y, { hp with chain := hp.chain.imp imp }, imp e⟩, eq⟩

/-- Opening immediately after a reserved tail keeps the other prescribed
steps, including any one adjacent to the cut. -/
theorem Span.cut (h : Span (Locked G R t) T) (sr : s ∈ R) (st : s ∈ T) :
    ∃ p, Path (Locked G R t) T (t s) s p ∧ p.toFinset = T := by
  obtain ⟨q, cyc, eq⟩ := h
  have mem : s ∈ q := List.mem_toFinset.mp (by rwa [eq])
  obtain ⟨a, b, path, close⟩ := cyc
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp mem
  have rot : ∃ y p, Path (Locked G R t) T s y p ∧ Locked G R t y s ∧ p.toFinset = T := by
    by_cases nil : l = []
    · subst l
      have sa : s = a := by simpa using path.first
      subst a
      exact ⟨_, _, path, close, eq⟩
    have start : Path (Locked G R t) T a (l.getLast nil) l := by
      refine ⟨(List.nodup_append.mp path.nodup).1, path.chain.left_of_append,
        fun x hx => path.inside x (List.mem_append_left _ hx), ?_,
        List.getLast?_eq_some_getLast nil⟩
      have := path.first
      rwa [List.head?_append_of_ne_nil _ nil] at this
    have link := (List.isChain_append.mp path.chain).2.2 (l.getLast nil)
      (by simp [List.getLast?_eq_some_getLast nil]) s (by simp)
    have sep := (List.nodup_append'.mp path.nodup).2.2.symm
    exact ⟨_, _, path.suffix.append start close sep, link,
      by rwa [List.toFinset_append, union_comm, ← List.toFinset_append]⟩
  obtain ⟨y, p, hp, e, full⟩ := rot
  obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.mp hp.first
  cases l' with
  | nil =>
    have sy : s = y := by simpa using hp.last
    subst y
    exact ⟨[s], by rw [← e.2 sr]; exact hp, full⟩
  | cons x l' =>
    have xt := (List.isChain_cons_cons.mp hp.chain).1.2 sr
    have suffix : Path (Locked G R t) T x y (x :: l') :=
      Path.suffix (p := [s]) hp
    rw [← xt]
    exact ⟨_, suffix.snoc st e (List.nodup_cons.mp hp.nodup).1,
      by simpa [List.toFinset_append, insert_comm] using full⟩

theorem Span.replace (h : Span (Locked G R t) T) (sub : R ⊆ T)
    (sr : s ∈ R) (hp : Path G B u v p) (dis : Disjoint p.toFinset T)
    (left : G s u) (right : G v (t s)) :
    Span (Locked G (R.erase s) t) (p.toFinset ∪ T) := by
  obtain ⟨q, hq, eq⟩ := h.cut sr (sub sr)
  have main : Path (Locked G (R.erase s) t) T (t s) s q :=
    { hq with chain := hq.chain.imp fun _ _ e => ⟨e.1, fun h => e.2 (mem_erase.mp h).2⟩ }
  have free : ∀ x ∈ p, x ∉ R.erase s :=
    fun _ hx hr => disjoint_left.mp dis (List.mem_toFinset.mpr hx) (sub (mem_erase.mp hr).2)
  have extra : Path (Locked G (R.erase s) t) (p.toFinset ∪ T) u v p :=
    { hp with
      inside := fun x hx => mem_union_left _ (List.mem_toFinset.mpr hx)
      chain := hp.chain.imp_of_mem_imp fun _ _ hx _ e => unlocked e (free _ hx) }
  have sep : List.Disjoint q p := fun x hx hy =>
    disjoint_left.mp dis (List.mem_toFinset.mpr hy) (hq.inside x hx)
  exact ⟨_, ⟨_, _, (main.mono subset_union_right).append extra
    (unlocked left (notMem_erase _ _)) sep, unlocked right (free _ hp.end_mem)⟩,
    by rw [List.toFinset_append, eq, union_comm]⟩

/-- Greedy assignment of distinct slots. The actual splice keeps every
other lock, so the assigned slots may be adjacent. -/
theorem insert_all {ok : V → V → List V → Prop} (rows : Bundle G B ok U n)
    (cyc : Span (Locked G R t) T) (sub : R ⊆ T) (apart : Disjoint U T)
    (slots : ∀ a b l, Path G B a b l → ok a b l →
      n ≤ (R.filter (fun s => G s a ∧ G b (t s))).card) :
    Span G (U ∪ T) := by
  induction rows generalizing R T with
  | nil =>
    rw [empty_union]
    exact cyc.relax (fun _ _ h => h.1)
  | @cons a b p U n hp good sep rows ih =>
    have count := slots a b p hp good
    obtain ⟨s, hs⟩ := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) count)
    obtain ⟨sr, left, right⟩ := mem_filter.mp hs
    obtain ⟨pt, ut⟩ := disjoint_union_left.mp apart
    have next := cyc.replace sub sr hp pt left right
    rw [union_assoc, union_left_comm]
    apply ih next ((erase_subset _ _).trans (sub.trans subset_union_right))
      (disjoint_union_right.mpr ⟨sep.symm, ut⟩)
    intro x y l hl ok
    let succeeds := fun z => G z x ∧ G y (t z)
    have step : R.filter succeeds ⊆ insert s ((R.erase s).filter succeeds) := by
      intro z hz
      obtain ⟨zr, prop⟩ := mem_filter.mp hz
      by_cases zs : z = s
      · exact mem_insert.mpr (.inl zs)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨zs, zr⟩, prop⟩)
    exact Nat.le_of_succ_le_succ ((slots _ _ _ hl ok).trans
      ((card_le_card step).trans (card_insert_le _ _)))

/-- From the supply of links, construct an actual cycle through every
base and additional vertex of the auxiliary digraph. -/
theorem Supply.span (supply : Supply G B X) (dis : Disjoint B X)
    (noLoops : ∀ x ∈ B, ¬ G x x) : Span G (B ∪ X) := by
  obtain ⟨r, R, t, h⟩ := supply
  obtain ⟨p, ⟨x, y, path, e⟩, sub⟩ := h.scaffold dis
  have cyc : Span (Locked G R t) p.toFinset := by
    exact ⟨p, ⟨_, _, { path with inside := fun _ hx => List.mem_toFinset.mpr hx }, e⟩, rfl⟩
  have small : p.toFinset ⊆ B ∪ X := fun _ hx => path.inside _ (List.mem_toFinset.mp hx)
  have ub : (B ∪ X) \ p.toFinset ⊆ B := by
    intro z hz
    obtain ⟨old, no⟩ := mem_sdiff.mp hz
    exact (mem_union.mp old).resolve_right (fun zx => no (sub (mem_union_right _ zx)))
  obtain ⟨n, le, cover⟩ := path_cover noLoops h.missing ub
  have all := insert_all cover cyc (subset_union_left.trans sub) sdiff_disjoint
    (fun a b _ hp _ => le.trans (h.slots a hp.start_in b hp.end_in))
  rwa [sdiff_union_of_subset small] at all

end Jackson.Joining
