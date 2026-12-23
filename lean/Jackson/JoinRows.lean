import Jackson.JoinPairs

/-! Passing between a family of paths and its auxiliary graph. -/

namespace Jackson.Joining

open Finset Packing
open scoped Classical

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {I J P Q S : Finset V} {f g : V → V} {L M : V → List V}
    {u v w x y a b s : V} {p q : List V} {n : ℕ}

def Steps (G : V → V → Prop) (f : V → V) (x y : V) := G (f x) y

/-- I indexes the paths by their first vertex. Their last vertices
are recorded by f, and their union is P. -/
structure Family (G : V → V → Prop) (P I : Finset V) (L : V → List V) (f : V → V) : Prop where
  paths : ∀ x ∈ I, Path G P x (f x) (L x)
  separate : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → List.Disjoint (L x) (L y)
  cover : ∀ v ∈ P, ∃ x ∈ I, v ∈ L x

namespace Family

omit [DecidableEq V] in
theorem sub (h : Family G P I L f) : I ⊆ P := fun _ hx => (h.paths _ hx).start_in

omit [DecidableEq V] in
theorem inj (h : Family G P I L f) : Set.InjOn f ↑I := by
  intro x hx y hy eq
  by_contra ne
  exact h.separate _ hx _ hy ne (h.paths _ hx).end_mem (eq.symm ▸ (h.paths _ hy).end_mem)

theorem from_bundle {ok : V → V → List V → Prop} (rows : Bundle G S ok P n) :
    P ⊆ S ∧ ∃ I L f, Family G P I L f ∧ I.card = n ∧ ∀ x ∈ I, ok x (f x) (L x) := by
  induction rows with
  | nil =>
    exact ⟨empty_subset _, ∅, fun _ => [], id, ⟨by simp, by simp, by simp⟩, rfl, by simp⟩
  | @cons a b p P n hp good dis _ ih =>
    obtain ⟨ps, I, L, f, fam, count, prop⟩ := ih
    have xsub : p.toFinset ⊆ S := fun _ hm => hp.inside _ (List.mem_toFinset.mp hm)
    have fresh : a ∉ I := fun m => disjoint_left.mp dis
      (List.mem_toFinset.mpr hp.start_mem) (fam.sub m)
    have sep : ∀ x ∈ I, List.Disjoint p (L x) :=
      fun x hx _ hz hm => disjoint_left.mp dis (List.mem_toFinset.mpr hz)
        ((fam.paths x hx).inside _ hm)
    have changed : ∀ x ∈ I, Function.update L a p x = L x ∧ Function.update f a b x = f x := by
      intro x hx
      have ne : x ≠ a := fun eq => fresh (eq ▸ hx)
      simp [ne]
    refine ⟨union_subset xsub ps, insert a I, Function.update L a p, Function.update f a b,
      ⟨?_, ?_, ?_⟩, by rw [card_insert_of_notMem fresh, count], ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [Function.update_self, Function.update_self]
        exact { hp with inside := fun _ hm => mem_union_left _ (List.mem_toFinset.mpr hm) }
      rw [(changed _ hx).1, (changed _ hx).2]
      exact (fam.paths _ hx).mono subset_union_right
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl | oldx
      · have mem := (mem_insert.mp hy).resolve_left (Ne.symm ne)
        rw [Function.update_self, (changed _ mem).1]
        exact sep _ mem
      rw [(changed _ oldx).1]
      rcases mem_insert.mp hy with rfl | oldy
      · rw [Function.update_self]
        exact (sep _ oldx).symm
      rw [(changed _ oldy).1]
      exact fam.separate _ oldx _ oldy ne
    · intro z hz
      rcases mem_union.mp hz with zp | zp
      · exact ⟨a, mem_insert_self _ _, by rw [Function.update_self]; exact List.mem_toFinset.mp zp⟩
      obtain ⟨x, hx, mem⟩ := fam.cover _ zp
      exact ⟨x, mem_insert_of_mem hx, by rwa [(changed _ hx).1]⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa using good
      rw [(changed _ hx).1, (changed _ hx).2]
      exact prop _ hx

theorem combine (h : Family G P I L f) (j : Family G Q J M g) (dis : Disjoint P Q) :
    Disjoint I J ∧ ∃ N e, Family G (P ∪ Q) (I ∪ J) N e ∧
      (∀ x ∈ I, N x = L x ∧ e x = f x) ∧ (∀ x ∈ J, N x = M x ∧ e x = g x) := by
  have d : Disjoint I J := Disjoint.mono h.sub j.sub dis
  let N := fun x => if x ∈ I then L x else M x
  let e := fun x => if x ∈ I then f x else g x
  have l : ∀ x ∈ I, N x = L x ∧ e x = f x := fun x hx => by simp [N, e, hx]
  have r : ∀ x ∈ J, N x = M x ∧ e x = g x := by
    intro x hx
    simp [N, e, disjoint_right.mp d hx]
  have sep : ∀ x ∈ I, ∀ y ∈ J, List.Disjoint (L x) (M y) :=
    fun x hx y hy _ hz hw =>
      disjoint_left.mp dis ((h.paths _ hx).inside _ hz) ((j.paths _ hy).inside _ hw)
  refine ⟨d, N, e, ⟨?_, ?_, ?_⟩, l, r⟩
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · rw [(l _ hx).1, (l _ hx).2]
      exact (h.paths _ hx).mono subset_union_left
    rw [(r _ hx).1, (r _ hx).2]
    exact (j.paths _ hx).mono subset_union_right
  · intro x hx y hy ne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · rw [(l _ hx).1, (l _ hy).1]
      exact h.separate _ hx _ hy ne
    · rw [(l _ hx).1, (r _ hy).1]
      exact sep _ hx _ hy
    · rw [(r _ hx).1, (l _ hy).1]
      exact (sep _ hy _ hx).symm
    · rw [(r _ hx).1, (r _ hy).1]
      exact j.separate _ hx _ hy ne
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, mem⟩ := h.cover _ hz
      exact ⟨_, mem_union_left _ hx, by rwa [(l _ hx).1]⟩
    obtain ⟨x, hx, mem⟩ := j.cover _ hz
    exact ⟨_, mem_union_right _ hx, by rwa [(r _ hx).1]⟩

omit [DecidableEq V] in
theorem expand_path (h : Family G P I L f) (hp : Path (Steps G f) I x y p) :
    Path G P x (f y) (p.flatMap L) := by
  induction p generalizing x with
  | nil => exact (hp.ne_nil rfl).elim
  | cons a p ih =>
    have ax : a = x := by simpa using hp.first
    subst a
    have row := h.paths x hp.start_in
    cases p with
    | nil =>
      have xy : x = y := by simpa using hp.last
      subst y
      simpa using row
    | cons b p =>
      have rest := ih (Path.suffix (p := [x]) hp)
      have link := (List.isChain_cons_cons.mp hp.chain).1
      have dis : List.Disjoint (L x) ((b :: p).flatMap L) := by
        intro z hz hm
        obtain ⟨w, hw, zw⟩ := List.mem_flatMap.mp hm
        have ne : x ≠ w := fun eq => (List.nodup_cons.mp hp.nodup).1 (eq.symm ▸ hw)
        exact h.separate x hp.start_in w (hp.inside w (.tail _ hw)) ne hz zw
      rw [List.flatMap_cons]
      exact row.append rest link dis

/-- Every row remains a contiguous block in the expansion. -/
theorem expand (h : Family G P I L f) (c : Span (Steps G f) I) : Span G P := by
  obtain ⟨p, ⟨x, y, hp, e⟩, eq⟩ := c
  have path := h.expand_path hp
  refine ⟨_, ⟨_, _, path, e⟩, ?_⟩
  apply Subset.antisymm
  · exact fun _ hx => path.inside _ (List.mem_toFinset.mp hx)
  intro z hz
  obtain ⟨v, vi, zv⟩ := h.cover _ hz
  have vp : v ∈ p := List.mem_toFinset.mp (by rwa [eq])
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, vp, zv⟩)

theorem cycle (h : Family G P I L f) (c : Span (Steps G f) I) (sub : P ⊆ S) :
    ∃ p, Cycle G S p ∧ P.card = p.length := by
  obtain ⟨p, ⟨x, y, hp, e⟩, eq⟩ := h.expand c
  exact ⟨p, ⟨_, _, hp.mono sub, e⟩, eq ▸ List.toFinset_card_of_nodup hp.nodup⟩

end Family
end Jackson.Joining
