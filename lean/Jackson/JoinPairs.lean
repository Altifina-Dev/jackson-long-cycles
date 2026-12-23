import Jackson.JoinBound

/-! Inserting the other pairs on links between consecutive singleton
vertices of the auxiliary cycle, §4.3. -/

namespace Jackson.Joining

open Finset Packing
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B X R S T U Y P : Finset V} {t : V → V} {r n : ℕ}
    {u v w x y a b s : V} {p q : List V}

private theorem record_steps (T : Finset V) (x : V)
    (chain : p.IsChain G) (nd : p.Nodup) (last : p.getLast? = some y) :
    ∃ t, p.IsChain (Locked G T t) ∧ t y = x := by
  induction p with
  | nil => simp at last
  | cons a p ih =>
    cases p with
    | nil => exact ⟨fun _ => x, .singleton _, rfl⟩
    | cons b p =>
      obtain ⟨ab, rest⟩ := List.isChain_cons_cons.mp chain
      obtain ⟨no, nd'⟩ := List.nodup_cons.mp nd
      have tail : (b :: p).getLast? = some y := by simpa using last
      obtain ⟨t, ch, endt⟩ := ih rest nd' tail
      have neq : ∀ z ∈ b :: p, z ≠ a := fun z hz eq => no (eq ▸ hz)
      refine ⟨Function.update t a b, List.isChain_cons_cons.mpr
        ⟨⟨ab, fun _ => by simp⟩, ?_⟩, ?_⟩
      · apply ch.imp_of_mem_imp
        intro i j hi _ e
        rw [Locked, Function.update_of_ne (neq i hi)]
        exact e
      rw [Function.update_of_ne (neq y (List.mem_of_mem_getLast? (by simp [tail]))), endt]

theorem Span.record (h : Span G T) :
    ∃ t, Span (Locked G T t) T ∧ T ⊆ T.image t := by
  obtain ⟨p, ⟨x, y, hp, e⟩, eq⟩ := h
  obtain ⟨t, ch, endt⟩ := record_steps T x hp.chain hp.nodup hp.last
  refine ⟨t, ⟨p, ⟨x, y, { hp with chain := ch }, e, fun _ => endt.symm⟩, eq⟩, ?_⟩
  intro z hz
  have zp : z ∈ p := List.mem_toFinset.mp (by rwa [eq])
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp zp
  by_cases nil : l = []
  · have eq : z = x := by simpa [nil] using hp.first
    exact mem_image.mpr ⟨y, hp.end_in, endt.trans eq.symm⟩
  have mem := hp.inside _ (List.mem_append_left _ (List.getLast_mem nil))
  have edge := (List.isChain_append.mp ch).2.2 (l.getLast nil)
    (by simp [List.getLast?_eq_some_getLast nil]) z (by simp)
  exact mem_image.mpr ⟨_, mem, (edge.2 mem).symm⟩

private def Any (_ _ : V) (_ : List V) := True

private theorem singleton_cover (G : V → V → Prop) (sub : U ⊆ P) :
    Bundle G P Any U U.card := by
  induction U using Finset.induction_on with
  | empty => simpa using Bundle.nil (G := G) (S := P) (ok := Any)
  | @insert x T fresh ih =>
    obtain ⟨xp, tp⟩ := insert_subset_iff.mp sub
    have row := Bundle.cons (Path.singleton xp) (show Any x x [x] from trivial)
      (by simp [fresh]) (ih tp)
    simpa [card_insert_of_notMem fresh] using row

/-- Either this path can be concatenated with another row, or its
end misses a distinct start in every row. -/
private theorem try_concat (rows : Bundle G P Any U n) (hp : Path G P x y p)
    (dis : Disjoint p.toFinset U) :
    Bundle G P Any (p.toFinset ∪ U) n ∨ n ≤ (U \ outNeighbors G P y).card := by
  induction rows with
  | nil => exact .inr (Nat.zero_le _)
  | @cons a b q T m hq _ apart rest ih =>
    obtain ⟨pq, pt⟩ := disjoint_union_right.mp dis
    by_cases link : G y a
    · left
      have sep : List.Disjoint p q := fun _ h h' =>
        disjoint_left.mp pq (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr h')
      have main := hp.append hq link sep
      rw [← union_assoc, ← List.toFinset_append]
      exact .cons main trivial
        (by rw [List.toFinset_append]; exact disjoint_union_left.mpr ⟨pt, apart⟩) rest
    rcases ih pt with join | count
    · left
      rw [union_left_comm]
      exact .cons hq trivial (disjoint_union_right.mpr ⟨pq.symm, apart⟩) join
    right
    have aq := List.mem_toFinset.mpr hq.start_mem
    have fresh : a ∉ T \ outNeighbors G P y :=
      fun h => disjoint_left.mp apart aq (mem_sdiff.mp h).1
    have sub : insert a (T \ outNeighbors G P y) ⊆
        (q.toFinset ∪ T) \ outNeighbors G P y :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ aq,
        fun h => link (mem_outNeighbors.mp h).2⟩, sdiff_subset_sdiff_left _ subset_union_right⟩
    have step := card_le_card sub
    rw [card_insert_of_notMem fresh] at step
    exact (Nat.succ_le_succ count).trans step

private theorem refine_rows {ok : V → V → List V → Prop} (rows : Bundle G P Any U n) :
    Bundle G P ok U n ∨ ∃ a b p T m, Path G P a b p ∧ ¬ ok a b p ∧
      Bundle G P Any T m ∧ Disjoint p.toFinset T ∧ p.toFinset ∪ T = U ∧ m + 1 = n := by
  induction rows with
  | nil => exact .inl .nil
  | @cons x y q U n hq _ apart rest ih =>
    by_cases good : ok x y q
    · rcases ih with ok' | ⟨a, b, p, T, m, hp, bad, rows, sep, eq, count⟩
      · exact .inl (.cons hq good apart ok')
      rw [← eq, disjoint_union_right] at apart
      exact .inr ⟨_, _, _, _, _, hp, bad, .cons hq trivial apart.2 rows,
        disjoint_union_right.mpr ⟨apart.1.symm, sep⟩, by rw [union_left_comm, eq],
        by rw [count]⟩
    exact .inr ⟨_, _, _, _, _, hq, good, rest, apart, rfl, rfl⟩

private def Ends (G : V → V → Prop) (P : Finset V) (n : ℕ)
    (_ : V) (y : V) (_ : List V) := (outNeighbors G P y).card + n ≤ P.card + 1

private theorem minimal_cover (G : V → V → Prop) (P : Finset V) :
    ∃ n, Bundle G P (Ends G P n) P n := by
  have ex : ∃ n, Bundle G P Any P n := ⟨_, singleton_cover G Subset.rfl⟩
  refine ⟨Nat.find ex, ?_⟩
  rcases refine_rows (ok := Ends G P (Nat.find ex)) (Nat.find_spec ex) with
    rows | ⟨a, b, p, T, m, hp, bad, rest, sep, eq, count⟩
  · exact rows
  rcases try_concat rest hp sep with join | missed
  · rw [eq] at join
    have := Nat.find_min' ex join
    omega
  have sub : T ⊆ P := by rw [← eq]; exact subset_union_right
  have out : outNeighbors G P b ⊆ P := fun _ hx => (mem_outNeighbors.mp hx).1
  have h₁ := missed.trans (card_le_card (sdiff_subset_sdiff_left _ sub))
  have h₂ := card_sdiff_add_card_eq_card out
  exact (bad (by unfold Ends; omega)).elim

/-- Insert an arbitrary matching of pairs, using the degree sum available
at the beginning and end of any concatenation. P indexes the pairs. -/
theorem Span.insert_pairs (h : Span G T) (dis : Disjoint P T)
    (links : ∀ a ∈ P, ∀ b ∈ P, T.card + P.card + 1 ≤ (inNeighbors G T a).card +
      (outNeighbors G T b).card + (outNeighbors G P b).card) : Span G (P ∪ T) := by
  obtain ⟨t, cyc, onto⟩ := h.record
  obtain ⟨n, rows⟩ := minimal_cover G P
  apply insert_all rows cyc Subset.rfl dis
  intro a b p hp ok
  let success := T.filter (fun s => G s a ∧ G b (t s))
  have contained : outNeighbors G T b ⊆ (success ∪ (T \ inNeighbors G T a)).image t := by
    intro x hx
    obtain ⟨xt, bx⟩ := mem_outNeighbors.mp hx
    obtain ⟨s, st, rfl⟩ := mem_image.mp (onto xt)
    refine mem_image.mpr ⟨s, ?_, rfl⟩
    by_cases sa : G s a
    · exact mem_union_left _ (mem_filter.mpr ⟨st, sa, bx⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨st, fun h => sa (mem_inNeighbors.mp h).2⟩)
  have step := ((card_le_card contained).trans card_image_le).trans (card_union_le _ _)
  have count := card_sdiff_add_card_eq_card (show inNeighbors G T a ⊆ T from
    fun _ hx => (mem_inNeighbors.mp hx).1)
  have sum := links a hp.start_in b hp.end_in
  unfold Ends at ok
  change n ≤ success.card
  omega

end Jackson.Joining
