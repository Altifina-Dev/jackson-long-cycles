import Jackson.Basic

/-! Suffix transfers and the minimum-support argument of §6.2.

A predecessor function is consulted only on noninitial vertices. Its injectivity
gives at most one successor and the absence of a closed nonempty subset rules
out a directed cycle. This representation allows singleton paths.
-/

namespace Jackson.Packing

open Finset Function

variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {S H P F D C : Finset V} {f g : V → V} {v z : V}

def Closed (f : V → V) (C : Finset V) : Prop := ∀ x ∈ C, f x ∈ C

def Acyclic (D : Finset V) (f : V → V) : Prop :=
  ∀ C ⊆ D, C.Nonempty → Closed f C → False

structure Links (G : V → V → Prop) (H P : Finset V) (f : V → V) : Prop where
  starts : H ⊆ P
  edge : ∀ x ∈ P \ H, f x ∈ P ∧ G (f x) x
  inj : Set.InjOn f ↑(P \ H)

structure Valid (G : V → V → Prop) (H P : Finset V) (f : V → V) : Prop
    extends Links G H P f where
  acyclic : Acyclic (P \ H) f

def EndAt (H P : Finset V) (f : V → V) (v : V) : Prop :=
  v ∈ P ∧ ∀ x ∈ P \ H, f x ≠ v

def Free (H P F : Finset V) (f : V → V) (v : V) : Prop :=
  EndAt H P f v ∧ v ∉ F

theorem Links.change (h : Links G H P f) (_hz : z ∈ P \ H)
    (hv : EndAt H P f v) (e : G v z) : Links G H P (update f z v) where
  starts := h.starts
  edge x hx := by
    by_cases xz : x = z
    · subst x
      simpa using And.intro hv.1 e
    rw [update_of_ne xz]
    exact h.edge x hx
  inj := by
    intro x hx y hy he
    by_cases xz : x = z
    · subst x
      by_cases yz : y = z
      · exact yz.symm
      rw [update_self, update_of_ne yz] at he
      exact (hv.2 y hy he.symm).elim
    by_cases yz : y = z
    · subst y
      rw [update_self, update_of_ne xz] at he
      exact (hv.2 x hx he).elim
    rw [update_of_ne xz, update_of_ne yz] at he
    exact h.inj hx hy he

theorem Links.expose (h : Links G H P f) (hz : z ∈ P \ H) (hv : EndAt H P f v) :
    EndAt H P (update f z v) (f z) := by
  refine ⟨(h.edge z hz).1, ?_⟩
  intro x hx he
  by_cases xz : x = z
  · subst x
    rw [update_self] at he
    exact hv.2 z hz he.symm
  rw [update_of_ne xz] at he
  exact xz (h.inj hx hz he)

theorem Valid.extend (h : Valid G H P f) (hv : EndAt H P f v)
    (fresh : z ∉ P) (e : G v z) : Valid G H (insert z P) (update f z v) := by
  have old : ∀ {x}, x ∈ insert z P \ H → x ≠ z → x ∈ P \ H := by
    intro x hx ne
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_insert.mp hx).resolve_left ne, hx'⟩
  have edge : ∀ x ∈ insert z P \ H, update f z v x ∈ P ∧ G (update f z v x) x := by
    intro x hx
    by_cases xz : x = z
    · subst x
      simpa using And.intro hv.1 e
    rw [update_of_ne xz]
    exact h.edge x (old hx xz)
  refine ⟨⟨fun _ hx => mem_insert_of_mem (h.starts hx),
    fun x hx => ⟨mem_insert_of_mem (edge x hx).1, (edge x hx).2⟩, ?_⟩, ?_⟩
  · intro x hx y hy he
    by_cases xz : x = z
    · subst x
      by_cases yz : y = z
      · exact yz.symm
      rw [update_self, update_of_ne yz] at he
      exact (hv.2 y (old hy yz) he.symm).elim
    by_cases yz : y = z
    · subst y
      rw [update_self, update_of_ne xz] at he
      exact (hv.2 x (old hx xz) he).elim
    rw [update_of_ne xz, update_of_ne yz] at he
    exact h.inj (old hx xz) (old hy yz) he
  · intro C hC ne cl
    have sub : C \ {z} ⊆ P \ H := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      exact old (hC hx) (by simpa using hn)
    have step : ∀ x ∈ C, update f z v x ∈ C \ {z} := by
      intro x hx
      exact mem_sdiff.mpr ⟨cl x hx, fun eq =>
        fresh ((mem_singleton.mp eq) ▸ (edge x (hC hx)).1)⟩
    obtain ⟨x, hx⟩ := ne
    apply h.acyclic _ sub ⟨_, step x hx⟩
    intro y hy
    have yz : y ≠ z := by simpa using (mem_sdiff.mp hy).2
    simpa only [update_of_ne yz] using step y (mem_sdiff.mp hy).1

/-- In a transfer the predecessor of one vertex is changed to the free end.
The acyclicity test rules out taking a suffix on the same path. -/
inductive Witness (G : V → V → Prop) (H P F : Finset V) (f : V → V) : (V → V) → Prop
  | start : Witness G H P F f f
  | move {g : V → V} {v z : V} (old : Witness G H P F f g) (hz : z ∈ P \ H)
      (hv : Free H P F g v) (e : G v z) (ac : Acyclic (P \ H) (update g z v)) :
      Witness G H P F f (update g z v)

theorem Witness.trans {q : V → V} (a : Witness G H P F f g) (b : Witness G H P F g q) :
    Witness G H P F f q := by
  induction b with
  | start => exact a
  | move _ hz hv e ac ih => exact ih.move hz hv e ac

theorem Witness.valid (a : Witness G H P F f g) (h : Valid G H P f) : Valid G H P g := by
  induction a with
  | start => exact h
  | move _ hz hv e ac ih => exact ⟨ih.change hz hv.1 e, ac⟩

theorem Witness.fixed (a : Witness G H P F f g) (h : ∀ x ∈ F, EndAt H P f x) :
    ∀ x ∈ F, EndAt H P g x := by
  induction a with
  | start => exact h
  | @move g v z _ _ hv _ _ ih =>
    intro x hx
    refine ⟨(ih x hx).1, ?_⟩
    intro y hy
    by_cases yz : y = z
    · subst y
      rw [update_self]
      exact fun he => hv.2 (he.symm ▸ hx)
    rw [update_of_ne yz]
    exact (ih x hx).2 y hy

structure Trapped (G : V → V → Prop) (S H P F : Finset V) (f : V → V) : Prop where
  valid : Valid G H P f
  fixed : ∀ x ∈ F, EndAt H P f x
  children : ∀ g, Witness G H P F f g → ∀ v, Free H P F g v → outNeighbors G S v ⊆ P

open scoped Classical in
noncomputable def possible (G : V → V → Prop) (H P F : Finset V) (f : V → V) :=
  P.filter (fun v => ∃ g, Witness G H P F f g ∧ Free H P F g v)

open scoped Classical

theorem Witness.possible_mem (a : Witness G H P F f g) (hv : Free H P F g v) :
    v ∈ possible G H P F f := mem_filter.mpr ⟨hv.1.1, g, a, hv⟩

theorem Trapped.frozen (h : Trapped G S H P F f) (a : Witness G H P F f g)
    (no : f z ∉ possible G H P F f) : g z = f z := by
  induction a with
  | start => rfl
  | @move g v y old hy hv e ac ih =>
    by_cases zy : z = y
    · subst y
      have hfree : Free H P F (update g z v) (g z) := by
        refine ⟨(old.valid h.valid).expose hy hv.1, ?_⟩
        exact fun hf => (old.fixed h.fixed _ hf).2 z hy rfl
      exact (no (ih ▸ (old.move hy hv e ac).possible_mem hfree)).elim
    rw [update_of_ne zy, ih]

/-- A finite closed set of an injective map is invariant in both directions. -/
private theorem Closed.iff_mem (cl : Closed f C) (sub : C ⊆ D)
    (inj : Set.InjOn f ↑D) {x : V} (hx : x ∈ D) : f x ∈ C ↔ x ∈ C := by
  have eq : C.image f = C := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr cl
    · exact le_of_eq (card_image_iff.mpr (inj.mono (show (C : Set V) ⊆ D from sub))).symm
  refine ⟨fun h => ?_, cl x⟩
  obtain ⟨y, hy, he⟩ := mem_image.mp (show f x ∈ C.image f by rwa [eq])
  exact inj (sub hy) hx he ▸ hy

private theorem Acyclic.glue (small : Acyclic ((P \ C) \ H) f)
    (out : ∀ x ∈ (P \ C) \ H, f x ∉ C) (inside : Acyclic C f) :
    Acyclic (P \ H) f := by
  intro A hA ne cl
  by_cases sub : A ⊆ C
  · exact inside A sub ne cl
  obtain ⟨x, hx, no⟩ := not_subset.mp sub
  have trim : A \ C ⊆ (P \ C) \ H := by
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    obtain ⟨yp, yh⟩ := mem_sdiff.mp (hA hy)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yp, hn⟩, yh⟩
  apply small _ trim ⟨x, mem_sdiff.mpr ⟨hx, no⟩⟩
  exact fun y hy => mem_sdiff.mpr ⟨cl y (mem_sdiff.mp hy).1, out y (trim hy)⟩

private theorem trimmed {x : V} (hx : x ∈ (P \ C) \ H) : x ∈ P \ H ∧ x ∉ C := by
  obtain ⟨hy, hh⟩ := mem_sdiff.mp hx
  obtain ⟨hp, hc⟩ := mem_sdiff.mp hy
  exact ⟨mem_sdiff.mpr ⟨hp, hh⟩, hc⟩

private theorem trim_mem {x : V} (hx : x ∈ P \ H) (hn : x ∉ C) : x ∈ (P \ C) \ H := by
  obtain ⟨hp, hh⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp, hn⟩, hh⟩

/-- The suffix cut off by an attempted transfer that creates a cycle. -/
private structure Cut (G : V → V → Prop) (H P C : Finset V) (g : V → V) (z v : V) :
    Prop where
  valid : Valid G H P g
  ends : EndAt H P g v
  arc : G v z
  sub : C ⊆ P \ H
  first : z ∈ C
  closed : Closed (update g z v) C

private theorem Cut.last (h : Cut G H P C g z v) : v ∈ C := by
  simpa using h.closed z h.first

private theorem Cut.cross (h : Cut G H P C g z v) {x : V} (hx : x ∈ P \ H) (ne : x ≠ z) :
    g x ∈ C ↔ x ∈ C := by
  have inj := (h.valid.change (h.sub h.first) h.ends h.arc).inj
  simpa only [update_of_ne ne] using h.closed.iff_mem h.sub inj hx

private theorem Cut.before (h : Cut G H P C g z v) : g z ∉ C := by
  intro hz
  have inside : Closed g C := by
    intro x hx
    by_cases xz : x = z
    · exact xz.symm ▸ hz
    exact (h.cross (h.sub hx) xz).mpr hx
  exact h.valid.acyclic _ h.sub ⟨_, h.first⟩ inside

private theorem Cut.large (h : Cut G H P C g z v) (orient : Oriented G) : 3 ≤ C.card := by
  let t := update g z v
  have l := h.valid.change (h.sub h.first) h.ends h.arc
  have a : t z ∈ C := h.closed z h.first
  have b : t (t z) ∈ C := h.closed _ a
  have e : G (t z) z := (l.edge _ (h.sub h.first)).2
  have d : G (t (t z)) (t z) := (l.edge _ (h.sub a)).2
  have ne₁ : t z ≠ z := fun u => orient e (by rw [u] at e ⊢; exact e)
  have ne₂ : t (t z) ≠ t z := fun u => orient d (by rw [u] at d ⊢; exact d)
  have ne₃ : t (t z) ≠ z := fun u => orient e (by rwa [u] at d)
  have sub : {t (t z), t z, z} ⊆ C := by
    exact insert_subset_iff.mpr ⟨b, insert_subset_iff.mpr ⟨a, singleton_subset_iff.mpr h.first⟩⟩
  simpa [ne₁, ne₂, ne₃] using card_le_card sub

private theorem Cut.trim (h : Cut G H P C g z v) :
    Valid G H (P \ C) g := by
  have sub : (P \ C) \ H ⊆ P \ H := fun _ hx => (trimmed hx).1
  refine ⟨⟨?_, ?_, h.valid.inj.mono (show (↑((P \ C) \ H) : Set V) ⊆ ↑(P \ H) from sub)⟩, ?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨h.valid.starts hx, fun hc => (mem_sdiff.mp (h.sub hc)).2 hx⟩
  · intro x hx
    obtain ⟨old, no⟩ := trimmed hx
    obtain ⟨hp, e⟩ := h.valid.edge x old
    have xz : x ≠ z := fun eq => no (eq.symm ▸ h.first)
    exact ⟨mem_sdiff.mpr ⟨hp, mt (h.cross old xz).mp no⟩, e⟩
  · exact fun A s => h.valid.acyclic A (s.trans sub)

private theorem Cut.fixed (h : Cut G H P C g z v) (hv : v ∉ F)
    (fixed : ∀ x ∈ F, EndAt H P g x) :
    ∀ x ∈ insert (g z) F, EndAt H (P \ C) g x := by
  intro x hx
  rcases mem_insert.mp hx with hx | hx
  · subst x
    refine ⟨mem_sdiff.mpr ⟨(h.valid.edge _ (h.sub h.first)).1, h.before⟩, ?_⟩
    intro y hy he
    obtain ⟨old, no⟩ := trimmed hy
    exact no ((h.valid.inj old (h.sub h.first) he).symm ▸ h.first)
  obtain ⟨hp, endx⟩ := fixed x hx
  have neq : v ≠ x := fun he => hv (he.symm ▸ hx)
  have no : x ∉ C := by
    intro hc
    have cl : Closed (update g z v) (C.erase x) := by
      intro y hy
      have yc := (mem_erase.mp hy).2
      refine mem_erase.mpr ⟨?_, h.closed y yc⟩
      by_cases yz : y = z
      · subst y
        simpa
      rw [update_of_ne yz]
      exact endx y (h.sub yc)
    have l := h.valid.change (h.sub h.first) h.ends h.arc
    have out := cl.iff_mem ((erase_subset x C).trans h.sub) l.inj (h.sub hc)
    have inC := h.closed x hc
    have ne : update g z v x ≠ x := by
      by_cases xz : x = z
      · simpa [xz] using neq
      rw [update_of_ne xz]
      exact endx x (h.sub hc)
    exact notMem_erase _ _ (out.mp (mem_erase.mpr ⟨ne, inC⟩))
  exact ⟨mem_sdiff.mpr ⟨hp, no⟩, fun y hy => endx y (trimmed hy).1⟩

omit [DecidableEq V] in
private theorem Acyclic.agree (ac : Acyclic D f) (eq : ∀ x ∈ D, g x = f x) : Acyclic D g := by
  intro A hA ne cl
  apply ac A hA ne
  intro x hx
  rw [← eq x (hA hx)]
  exact cl x hx

private theorem Valid.glue (small : Valid G H (P \ C) f)
    (eq : ∀ x ∈ (P \ C) \ H, g x = f x) (inside : Acyclic C g) : Acyclic (P \ H) g := by
  apply (small.acyclic.agree eq).glue _ inside
  intro x hx
  rw [eq x hx]
  exact (mem_sdiff.mp (small.edge x hx).1).2

private theorem Cut.free_lift {q : V → V} {w : V} (h : Cut G H P C g z v)
    (eq : ∀ x ∈ C, q x = g x) (hw : Free H (P \ C) (insert (g z) F) q w) :
    Free H P F q w := by
  obtain ⟨⟨hs, endw⟩, nf⟩ := hw
  obtain ⟨wp, wc⟩ := mem_sdiff.mp hs
  refine ⟨⟨wp, ?_⟩, fun wf => nf (mem_insert_of_mem wf)⟩
  intro x hx
  by_cases hc : x ∈ C
  · rw [eq x hc]
    by_cases xz : x = z
    · subst x
      exact fun he => nf (mem_insert.mpr (.inl he.symm))
    exact fun he => wc (he ▸ (h.cross hx xz).mpr hc)
  exact endw x (trim_mem hx hc)

/-- Every move on a smaller witness lifts while keeping exactly the same
predecessors throughout the removed suffix, even at its first vertex. -/
private theorem Cut.lift {q : V → V} (h : Cut G H P C g z v)
    (a : Witness G H (P \ C) (insert (g z) F) g q) :
    Witness G H P F g q ∧ ∀ x ∈ C, q x = g x := by
  induction a with
  | start => exact ⟨.start, fun _ _ => rfl⟩
  | @move q w y old hy hw e ac ih =>
    obtain ⟨witness, eq⟩ := ih
    obtain ⟨ym, yn⟩ := trimmed hy
    have eq' : ∀ x ∈ C, update q y w x = g x := by
      intro x hx
      rw [update_of_ne (show x ≠ y from fun e => yn (e ▸ hx)), eq x hx]
    have small : Valid G H (P \ C) (update q y w) :=
      (old.move hy hw e ac).valid h.trim
    refine ⟨witness.move ym (h.free_lift eq hw) e ?_, eq'⟩
    apply small.glue (fun _ _ => rfl)
    exact (show Acyclic C g from fun A hA => h.valid.acyclic _ (hA.trans h.sub)).agree eq'

private theorem Cut.break_cycle {t : V} (h : Cut G H P C g z v) (ht : t ∈ C)
    (outside : f t ∉ C)
    (same : ∀ x ∈ C, x ≠ t → f x = update g z v x) : Acyclic C f := by
  intro A sub ne closed
  have no : t ∉ A := fun ha => outside (sub (closed _ ha))
  have cl : Closed (update g z v) A := by
    intro x hx
    rw [← same x (sub hx) (fun u => no (u ▸ hx))]
    exact closed x hx
  by_cases za : z ∈ A
  · have inj := (h.valid.change (h.sub h.first) h.ends h.arc).inj
    apply h.valid.acyclic (C \ A) ((sdiff_subset).trans h.sub) ⟨_, mem_sdiff.mpr ⟨ht, no⟩⟩
    intro x hx
    obtain ⟨xc, xa⟩ := mem_sdiff.mp hx
    have xz : x ≠ z := fun u => xa (u.symm ▸ za)
    rw [← update_of_ne xz v g]
    exact mem_sdiff.mpr ⟨h.closed x xc,
      mt (cl.iff_mem (sub.trans h.sub) inj (h.sub xc)).mp xa⟩
  apply h.valid.acyclic _ (sub.trans h.sub) ne
  intro x hx
  have xz : x ≠ z := fun u => za (u ▸ hx)
  simpa only [update_of_ne xz] using cl x hx

/-- A child anywhere in the removed suffix exposes its old predecessor.
For a child strictly after the cut, the second transfer uses the closing arc. -/
private theorem Cut.expose {q : V → V} {w t : V} (h : Cut G H P C g z v) (nv : v ∉ F)
    (small : Witness G H (P \ C) (insert (g z) F) g q)
    (hw : Free H (P \ C) (insert (g z) F) q w) (ht : t ∈ C) (e : G w t) :
    ∃ r, Witness G H P F g r ∧ EndAt H P r (g z) := by
  obtain ⟨big, eq⟩ := h.lift small
  have old := big.valid h.valid
  have valid := small.valid h.trim
  have free := h.free_lift eq hw
  have wc := (mem_sdiff.mp hw.1.1).2
  have stable : ∀ x ∈ (P \ C) \ H, update q t w x = q x := by
    intro x hx
    exact update_of_ne (show x ≠ t from fun he => (trimmed hx).2 (he.symm ▸ ht)) _ _
  have ac : Acyclic (P \ H) (update q t w) := by
    apply valid.glue stable
    intro A sub ne cl
    have no : t ∉ A := fun ha => wc (by simpa using sub (cl t ha))
    apply h.valid.acyclic _ (sub.trans h.sub) ne
    intro x hx
    have xt : x ≠ t := fun u => no (u ▸ hx)
    rw [← eq x (sub hx), ← update_of_ne xt w q]
    exact cl x hx
  have first := big.move (h.sub ht) free e ac
  by_cases tz : t = z
  · subst t
    exact ⟨_, first, eq z h.first ▸ old.expose (h.sub ht) free.1⟩
  have vfree : Free H P F (update q t w) v := by
    refine ⟨⟨h.ends.1, ?_⟩, nv⟩
    intro x hx
    by_cases xt : x = t
    · subst x
      rw [update_self]
      exact fun e => wc (e.symm ▸ h.last)
    rw [update_of_ne xt]
    by_cases xc : x ∈ C
    · rw [eq x xc]
      exact h.ends.2 x hx
    have outside := (mem_sdiff.mp (valid.edge x (trim_mem hx xc)).1).2
    exact fun e => outside (e.symm ▸ h.last)
  have ac' : Acyclic (P \ H) (update (update q t w) z v) := by
    apply valid.glue
    · intro x hx
      have xz : x ≠ z := fun u => (trimmed hx).2 (u.symm ▸ h.first)
      rw [update_of_ne xz, stable x hx]
    apply h.break_cycle ht
    · simpa only [update_of_ne tz, update_self] using wc
    intro x hx xt
    by_cases xz : x = z
    · subst x
      simp
    rw [update_of_ne xz, update_of_ne xz, update_of_ne xt, eq x hx]
  refine ⟨_, first.move (h.sub h.first) vfree h.arc ac', ?_⟩
  have he := (first.valid h.valid).expose (h.sub h.first) vfree.1
  rw [update_of_ne (Ne.symm tz), eq z h.first] at he
  exact he

/-- An arc to a vertex whose predecessor is frozen allows a smaller
trapped packing, with one more specified end and at least three vertices lost. -/
private theorem Trapped.shrink (h : Trapped G S H P F f) (orient : Oriented G)
    (a : Witness G H P F f g) (hv : Free H P F g v)
    (hz : z ∈ P \ H) (e : G v z) (no : f z ∉ possible G H P F f) :
    ∃ C ⊆ P, 3 ≤ C.card ∧ g z ∉ F ∧ Trapped G S H (P \ C) (insert (g z) F) g := by
  have old := a.valid h.valid
  have nf : g z ∉ F := fun hf => (a.fixed h.fixed _ hf).2 _ hz rfl
  have frozen : g z ∉ possible G H P F f := by rwa [h.frozen a no]
  have blocked : ¬ Acyclic (P \ H) (update g z v) := by
    intro ac
    exact frozen ((a.move hz hv e ac).possible_mem ⟨old.expose hz hv.1, nf⟩)
  have cut : ∃ C, Cut G H P C g z v := by
    by_contra none
    apply blocked
    intro C sub ne cl
    have zc : z ∈ C := by
      by_contra zn
      apply old.acyclic _ sub ne
      intro x hx
      have xz : x ≠ z := fun u => zn (u ▸ hx)
      simpa only [update_of_ne xz] using cl x hx
    exact none ⟨C, old, hv.1, e, sub, zc, cl⟩
  obtain ⟨C, hc⟩ := cut
  refine ⟨C, hc.sub.trans sdiff_subset, hc.large orient, nf,
    hc.trim, hc.fixed hv.2 (a.fixed h.fixed), ?_⟩
  intro q small w hw t ht
  obtain ⟨lift, eq⟩ := hc.lift small
  refine mem_sdiff.mpr ⟨h.children _ (a.trans lift) _ (hc.free_lift eq hw) ht, ?_⟩
  intro tc
  obtain ⟨r, hr, endr⟩ := hc.expose hv.2 small hw tc (mem_outNeighbors.mp ht).2
  exact frozen ((a.trans hr).possible_mem ⟨endr, nf⟩)

private theorem Trapped.count (h : Trapped G S H P F f) :
    ∃ Y ⊆ P, H ⊆ Y ∧ Y.card = (possible G H P F f).card + F.card ∧
      ∀ z ∈ P, z ∉ Y → z ∈ P \ H ∧ f z ∉ possible G H P F f := by
  let R := possible G H P F f
  let Z := (P \ H).filter (fun z => f z ∉ R)
  have sub : Z ⊆ P \ H := filter_subset _ _
  have subP : Z ⊆ P := sub.trans sdiff_subset
  have rp : R ⊆ P := filter_subset _ _
  have fp : F ⊆ P := fun _ hx => (h.fixed _ hx).1
  have dis : Disjoint R F := by
    apply disjoint_left.mpr
    intro v hv
    obtain ⟨_, g, _, hg⟩ := mem_filter.mp hv
    exact hg.2
  have eq : Z.image f = P \ (R ∪ F) := by
    ext v
    constructor
    · intro hv
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
      refine mem_sdiff.mpr ⟨(h.valid.edge z (sub hz)).1, ?_⟩
      intro hu
      rcases mem_union.mp hu with hr | hf
      · exact (mem_filter.mp hz).2 hr
      exact (h.fixed _ hf).2 z (sub hz) rfl
    intro hv
    obtain ⟨vp, no⟩ := mem_sdiff.mp hv
    have nr : v ∉ R := fun hr => no (mem_union_left _ hr)
    have nf : v ∉ F := fun hf => no (mem_union_right _ hf)
    by_contra miss
    apply nr
    apply Witness.possible_mem (.start (G := G) (H := H) (P := P) (F := F) (f := f))
    refine ⟨⟨vp, ?_⟩, nf⟩
    intro x hx he
    exact miss (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, he.symm ▸ nr⟩, he⟩)
  have inj := h.valid.inj.mono (show (Z : Set V) ⊆ ↑(P \ H) from sub)
  have count := card_sdiff_add_card_eq_card (union_subset rp fp)
  rw [← eq, card_image_iff.mpr inj, card_union_of_disjoint dis] at count
  have rest := card_sdiff_add_card_eq_card subP
  refine ⟨P \ Z, sdiff_subset, ?_, ?_, ?_⟩
  · intro x hx
    exact mem_sdiff.mpr ⟨h.valid.starts hx, fun hz => (mem_sdiff.mp (sub hz)).2 hx⟩
  · change (P \ Z).card = R.card + F.card
    omega
  · intro z hz no
    have zmem : z ∈ Z := by
      by_contra miss
      exact no (mem_sdiff.mpr ⟨hz, miss⟩)
    exact mem_filter.mp zmem

/-- Failure of a one-vertex extension forces a common set of children.
The auxiliary support may be smaller than the original support. -/
theorem common_children {U : Finset V} {cap : ℕ} (orient : Oriented G)
    (init : Valid G H U f) (size : U.card ≤ cap)
    (fail : ¬ ∃ z ∈ S \ U, ∃ q, Valid G H (insert z U) q) :
    ∃ (P R Y : Finset V) (b : ℕ), P ⊆ U ∧ H ⊆ P ∧ R ⊆ P ∧ H ⊆ Y ∧ Y ⊆ P ∧
      P.card + 3 * b ≤ cap ∧ Y.card = R.card + b ∧
      ∀ v ∈ R, outNeighbors G S v ⊆ Y := by
  have trap : Trapped G S H U ∅ f := by
    refine ⟨init, by simp, ?_⟩
    intro g a v hv z hz
    by_contra fresh
    obtain ⟨zs, e⟩ := mem_outNeighbors.mp hz
    exact fail ⟨z, mem_sdiff.mpr ⟨zs, fresh⟩, _, (a.valid init).extend hv.1 fresh e⟩
  let test := fun n : ℕ => ∃ (P F : Finset V) (f : V → V), P ⊆ U ∧ P.card = n ∧
    P.card + 3 * F.card ≤ cap ∧ Trapped G S H P F f
  have ok : ∃ n, test n := ⟨U.card, U, ∅, f, Subset.rfl, rfl, by simpa using size, trap⟩
  obtain ⟨P, F, g, pu, eq, budget, h⟩ := Nat.find_spec ok
  obtain ⟨Y, yp, hy, count, outside⟩ := h.count
  refine ⟨P, possible G H P F g, Y, F.card, pu, h.valid.starts, filter_subset _ _,
    hy, yp, budget, count, ?_⟩
  intro v hv z hz
  obtain ⟨_, q, a, free⟩ := mem_filter.mp hv
  by_contra miss
  obtain ⟨zh, no⟩ := outside z (h.children q a v free hz) miss
  obtain ⟨C, sub, big, nf, small⟩ := h.shrink orient a free zh (mem_outNeighbors.mp hz).2 no
  have drop := card_sdiff_add_card_eq_card sub
  have rise := card_insert_of_notMem nf
  have least := Nat.find_min' ok (show test (P \ C).card from
    ⟨_, _, _, sdiff_subset.trans pu, rfl, by omega, small⟩)
  omega

/-- Explicit disjoint paths. Each edge agrees with the supplied predecessor
map on its head. -/
structure Rows (G : V → V → Prop) (H P : Finset V) (f : V → V) (L : V → List V) :
    Prop where
  paths : ∀ u ∈ H, ∃ t, Path G P u t (L u)
  cover : ∀ x ∈ P, ∃ u ∈ H, x ∈ L u
  unique : ∀ u ∈ H, ∀ v ∈ H, ∀ x, x ∈ L u → x ∈ L v → u = v
  follows : ∀ u ∈ H, (L u).IsChain (fun x y => f y = x ∧ y ∉ H)

variable {L : V → List V} {u t : V} {p : List V}

omit [DecidableEq V] in
theorem Rows.disjoint (h : Rows G H P f L) (hu : u ∈ H) (hv : v ∈ H) (ne : u ≠ v) :
    List.Disjoint (L u) (L v) := fun x hx hy => ne (h.unique u hu v hv x hx hy)

private theorem chain_terminal (hp : Path G P u t p)
    (chain : p.IsChain (fun x y => f y = x ∧ y ∉ H))
    (hv : v ∈ p) (e : EndAt H P f v) : v = t := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hv
  cases r with
  | nil => simpa using hp.last
  | cons w r =>
    have x := (List.isChain_cons_cons.mp (List.isChain_split.mp chain).2).1
    have wm : w ∈ P := hp.inside _ (List.mem_append_right _ (by simp))
    exact (e.2 w (mem_sdiff.mpr ⟨wm, x.2⟩) x.1).elim

private theorem Rows.add (h : Rows G H P f L) (fresh : z ∉ P) (nz : z ∉ H)
    (endv : EndAt H P f (f z)) (e : G (f z) z) :
    ∃ L', Rows G H (insert z P) f L' := by
  obtain ⟨u, hu, mem⟩ := h.cover _ endv.1
  obtain ⟨t, ht⟩ := h.paths u hu
  have eq := chain_terminal ht (h.follows u hu) mem endv
  subst t
  let R := update L u (L u ++ [z])
  have contains : ∀ x ∈ H, ∀ w, w ∈ R x ↔ w ∈ L x ∨ (x = u ∧ w = z) := by
    intro x _ w
    by_cases xu : x = u
    · subst x
      simp [R]
    simp [R, xu]
  have miss : ∀ x ∈ H, z ∉ L x := by
    intro x hx hz
    obtain ⟨_, hp⟩ := h.paths x hx
    exact fresh (hp.inside _ hz)
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases xu : x = u
    · subst x
      refine ⟨z, ?_⟩
      rw [show R u = L u ++ [z] from update_self _ _ _]
      exact (ht.mono (subset_insert _ _)).snoc (mem_insert_self _ _) e (miss _ hu)
    obtain ⟨y, hp⟩ := h.paths x hx
    exact ⟨y, by simpa only [R, update_of_ne xu] using hp.mono (subset_insert z P)⟩
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨u, hu, (contains _ hu _).mpr (.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨x, hx, hw⟩ := h.cover _ hw
    exact ⟨x, hx, (contains _ hx _).mpr (.inl hw)⟩
  · intro x hx y hy w hw hw'
    rcases (contains x hx w).mp hw with h₁ | ⟨xu, wz⟩ <;>
      rcases (contains y hy w).mp hw' with h₂ | ⟨yu, wz'⟩
    · exact h.unique x hx y hy w h₁ h₂
    · exact (miss x hx (wz' ▸ h₁)).elim
    · exact (miss y hy (wz ▸ h₂)).elim
    · exact xu.trans yu.symm
  · intro x hx
    by_cases xu : x = u
    · subst x
      rw [show R u = L u ++ [z] from update_self _ _ _]
      apply (h.follows u hu).append (.singleton _)
      simp [ht.last, nz]
    simpa only [R, update_of_ne xu] using h.follows x hx

/-- Every acyclic predecessor packing gives a disjoint family of actual
directed paths. Begin with the prescribed starts and add a vertex whose
predecessor is already covered. -/
theorem Valid.rows (h : Valid G H P f) : ∃ L, Rows G H P f L := by
  have init : Rows G H H f (fun x => [x]) := by
    refine ⟨fun x hx => ⟨x, Path.singleton hx⟩, fun x hx => ⟨x, hx, by simp⟩,
      ?_, fun _ _ => .singleton _⟩
    intro u _ v _ x hx hy
    exact (List.mem_singleton.mp hx).symm.trans (List.mem_singleton.mp hy)
  let test := fun n : ℕ => ∃ T : Finset V, H ⊆ T ∧ T ⊆ P ∧ (P \ T).card = n ∧
    ∃ L, Rows G H T f L
  have someRows : ∃ n, test n := ⟨_, H, Subset.rfl, h.starts, rfl, _, init⟩
  obtain ⟨T, ht, tp, size, L, rows⟩ := Nat.find_spec someRows
  by_cases pt : P ⊆ T
  · have eq := Subset.antisymm tp pt
    exact ⟨L, eq ▸ rows⟩
  obtain ⟨x, xp, xt⟩ := not_subset.mp pt
  have sub : P \ T ⊆ P \ H := sdiff_subset_sdiff Subset.rfl ht
  have next : ∃ z ∈ P \ T, f z ∈ T := by
    by_contra miss
    apply h.acyclic _ sub ⟨_, mem_sdiff.mpr ⟨xp, xt⟩⟩
    intro y hy
    exact mem_sdiff.mpr ⟨(h.edge _ (sub hy)).1, fun ym => miss ⟨y, hy, ym⟩⟩
  obtain ⟨z, hz, zt⟩ := next
  have endv : EndAt H T f (f z) := by
    refine ⟨zt, ?_⟩
    intro y hy he
    have eq := h.inj (sdiff_subset_sdiff_left H tp hy) (sub hz) he
    exact (mem_sdiff.mp hz).2 (eq ▸ (mem_sdiff.mp hy).1)
  obtain ⟨L', rows'⟩ := rows.add (mem_sdiff.mp hz).2 (mem_sdiff.mp (sub hz)).2
    endv (h.edge _ (sub hz)).2
  have step := insert_subset_iff.mpr ⟨(mem_sdiff.mp hz).1, tp⟩
  have least := Nat.find_min' someRows (show test (P \ insert z T).card from
    ⟨_, ht.trans (subset_insert _ _), step, rfl, _, rows'⟩)
  have a := card_sdiff_add_card_eq_card tp
  have b := card_sdiff_add_card_eq_card step
  have c := card_insert_of_notMem (mem_sdiff.mp hz).2
  omega

/-- The starting rows consist of the arcs from B to all the nonstarts of K
and singleton paths at the other starts. -/
structure Base (G : V → V → Prop) (K H B : Finset V) (mate : V → V) : Prop where
  starts : H ⊆ K
  paired : B ⊆ H
  mates : B.image mate = K \ H
  inj : Set.InjOn mate ↑B
  edge : ∀ b ∈ B, G b (mate b)

variable {K B : Finset V} {mate : V → V}

theorem Base.partner (h : Base G K H B mate) (hv : v ∈ B) : mate v ∈ K \ H := by
  rw [← h.mates]
  exact mem_image_of_mem _ hv

theorem Base.size (h : Base G K H B mate) : K.card = H.card + B.card := by
  have := card_sdiff_add_card_eq_card h.starts
  rw [← h.mates, card_image_iff.mpr h.inj] at this
  omega

private noncomputable def original (B : Finset V) (mate : V → V) (z : V) :=
  if h : ∃ v ∈ B, mate v = z then Classical.choose h else z

private theorem Base.inverse (h : Base G K H B mate) (hv : v ∈ B) :
    original B mate (mate v) = v := by
  have ex : ∃ w ∈ B, mate w = mate v := ⟨v, hv, rfl⟩
  rw [original, dite_eq_left ex]
  exact h.inj (Classical.choose_spec ex).1 hv (Classical.choose_spec ex).2

theorem Base.seed (h : Base G K H B mate) : ∃ f, Valid G H K f := by
  refine ⟨original B mate, ⟨h.starts, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [← h.mates] at hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    rw [h.inverse hv]
    exact ⟨h.starts (h.paired hv), h.edge _ hv⟩
  · intro x hx y hy he
    change x ∈ K \ H at hx
    change y ∈ K \ H at hy
    rw [← h.mates] at hx hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    rw [h.inverse hv, h.inverse hw] at he
    exact congrArg mate he
  · intro A sub ne cl
    obtain ⟨x, hx⟩ := ne
    have xk := sub hx
    rw [← h.mates] at xk
    obtain ⟨v, hv, rfl⟩ := mem_image.mp xk
    have old := cl _ hx
    rw [h.inverse hv] at old
    exact (mem_sdiff.mp (sub old)).2 (h.paired hv)

/-- Take a set T of starts that includes the singleton b. All their current
successors must be among their original mates. A maximal such T is closed
under the operation of taking a mate and then its current predecessor in B. -/
private theorem Base.alternating (h : Base G K H B mate) (kp : K ⊆ P)
    (old : Valid G H P f) {b : V} (hb : b ∈ B) (single : b ∉ (P \ H).image f) :
    ∃ T ⊆ B, b ∈ T ∧ (∀ z ∈ P \ H, f z ∈ T → z ∈ T.image mate) ∧
      ∀ v ∈ T, f (mate v) ∈ B → f (mate v) ∈ T := by
  let test := fun n : ℕ => ∃ T ⊆ B, (B \ T).card = n ∧ b ∈ T ∧
    ∀ z ∈ P \ H, f z ∈ T → z ∈ T.image mate
  have ex : ∃ n, test n := by
    refine ⟨_, {b}, singleton_subset_iff.mpr hb, rfl, mem_singleton_self _, ?_⟩
    intro z hz mem
    exact (single (mem_image.mpr ⟨_, hz, mem_singleton.mp mem⟩)).elim
  obtain ⟨T, tb, size, bt, safe⟩ := Nat.find_spec ex
  refine ⟨T, tb, bt, safe, ?_⟩
  intro v hv active
  by_contra outside
  have sub := insert_subset_iff.mpr ⟨active, tb⟩
  have step : test (B \ insert (f (mate v)) T).card := by
    refine ⟨_, sub, rfl, mem_insert_of_mem bt, ?_⟩
    intro z hz mem
    rcases mem_insert.mp mem with eq | mem
    · have eq' := old.inj hz (sdiff_subset_sdiff_left H kp (h.partner (tb hv))) eq
      exact mem_image.mpr ⟨v, mem_insert_of_mem hv, eq'.symm⟩
    exact image_subset_image (subset_insert _ _) (safe z hz mem)
  have least := Nat.find_min' ex step
  have a := card_sdiff_add_card_eq_card tb
  have b := card_sdiff_add_card_eq_card sub
  have c := card_insert_of_notMem outside
  omega

private theorem Base.improve (h : Base G K H B mate) (kp : K ⊆ P)
    (old : Valid G H P f) {b : V} (hb : b ∈ B) (single : b ∉ (P \ H).image f) :
    ∃ g, Valid G H P g ∧ insert b (B ∩ (P \ H).image f) ⊆ B ∩ (P \ H).image g := by
  obtain ⟨T, tb, bt, safe, closed⟩ := h.alternating kp old hb single
  let g := fun z => if z ∈ T.image mate then original B mate z else f z
  have changed : ∀ v ∈ T, g (mate v) = v := by
    intro v hv
    exact (ite_eq_left (mem_image_of_mem mate hv)).trans (h.inverse (tb hv))
  have unchanged : ∀ z ∈ P \ H, z ∉ T.image mate → g z = f z ∧ g z ∉ T := by
    intro z hz no
    dsimp [g]
    rw [ite_eq_right no]
    exact ⟨rfl, mt (safe z hz) no⟩
  have valid : Valid G H P g := by
    refine ⟨⟨old.starts, ?_, ?_⟩, ?_⟩
    · intro z hz
      by_cases mem : z ∈ T.image mate
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp mem
        rw [changed v hv]
        exact ⟨old.starts (h.paired (tb hv)), h.edge v (tb hv)⟩
      rw [(unchanged z hz mem).1]
      exact old.edge _ hz
    · intro x hx y hy he
      by_cases xm : x ∈ T.image mate
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp xm
        rw [changed v hv] at he
        by_cases ym : y ∈ T.image mate
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp ym
          rw [changed w hw] at he
          exact congrArg mate he
        exact ((unchanged y hy ym).2 (he ▸ hv)).elim
      by_cases ym : y ∈ T.image mate
      · obtain ⟨w, hw, rfl⟩ := mem_image.mp ym
        rw [changed w hw] at he
        exact ((unchanged x hx xm).2 (he.symm ▸ hw)).elim
      rw [(unchanged x hx xm).1, (unchanged y hy ym).1] at he
      exact old.inj hx hy he
    · intro A sub ne cl
      apply old.acyclic _ sub ne
      intro z hz
      have mem := cl z hz
      by_cases zm : z ∈ T.image mate
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp zm
        rw [changed v hv] at mem
        exact ((mem_sdiff.mp (sub mem)).2 (h.paired (tb hv))).elim
      rwa [(unchanged z (sub hz) zm).1] at mem
  have replaced : T ⊆ B ∩ (P \ H).image g := by
    intro v hv
    exact mem_inter.mpr ⟨tb hv, mem_image.mpr
      ⟨_, sdiff_subset_sdiff_left H kp (h.partner (tb hv)), changed v hv⟩⟩
  refine ⟨g, valid, insert_subset_iff.mpr ⟨replaced bt, ?_⟩⟩
  intro v hv
  obtain ⟨vb, vm⟩ := mem_inter.mp hv
  obtain ⟨z, hz, rfl⟩ := mem_image.mp vm
  by_cases zm : z ∈ T.image mate
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp zm
    exact replaced (closed x hx vb)
  exact mem_inter.mpr ⟨vb, mem_image.mpr ⟨_, hz, (unchanged z hz zm).1⟩⟩

/-- On the same support all paired starts can be made nonsingletons.
The extremal quantity counts all paired starts with a successor. -/
theorem Base.recover (h : Base G K H B mate) (kp : K ⊆ P)
    (old : Valid G H P f) : ∃ g, Valid G H P g ∧ B ⊆ (P \ H).image g := by
  let test := fun n : ℕ => ∃ g, Valid G H P g ∧ (B \ (P \ H).image g).card = n
  have ex : ∃ n, test n := ⟨_, f, old, rfl⟩
  obtain ⟨g, valid, size⟩ := Nat.find_spec ex
  refine ⟨g, valid, ?_⟩
  intro b hb
  by_contra single
  obtain ⟨q, hq, gain⟩ := h.improve kp valid hb single
  have fresh : b ∉ B ∩ (P \ H).image g := fun h => single (mem_inter.mp h).2
  have count := card_le_card gain
  rw [card_insert_of_notMem fresh] at count
  have least := Nat.find_min' ex (show test (B \ (P \ H).image q).card from ⟨q, hq, rfl⟩)
  have a := card_sdiff_add_card_inter B ((P \ H).image g)
  have b := card_sdiff_add_card_inter B ((P \ H).image q)
  omega

omit [DecidableEq V] in
/-- A noninitial vertex and its predecessor occur in the same row. -/
theorem Rows.predecessor (h : Rows G H P f L) (hu : u ∈ H) (hz : z ∈ L u)
    (nz : z ∉ H) : f z ∈ L u := by
  obtain ⟨_, hp⟩ := h.paths _ hu
  have chain := h.follows u hu
  obtain ⟨l, r, eq⟩ := List.mem_iff_append.mp hz
  rw [eq] at chain ⊢
  by_cases nil : l = []
  · have first := hp.first
    rw [eq, nil] at first
    have ze : z = u := by simpa using first
    exact (nz (ze.symm ▸ hu)).elim
  have last := List.getLast?_eq_some_getLast nil
  have edge := (List.isChain_append.mp chain).2.2 (l.getLast nil) (by simp [last]) z (by simp)
  rw [edge.1]
  exact List.mem_append_left _ (List.getLast_mem nil)

theorem Rows.long_pair (h : Rows G H P f L) (base : Base G K H B mate)
    (active : B ⊆ (P \ H).image f) (hb : v ∈ B) : 2 ≤ (L v).length := by
  obtain ⟨z, hz, eq⟩ := mem_image.mp (active hb)
  obtain ⟨zp, nh⟩ := mem_sdiff.mp hz
  obtain ⟨u, hu, mem⟩ := h.cover _ zp
  have pred := h.predecessor hu mem nh
  rw [eq] at pred
  have vh := base.paired hb
  obtain ⟨_, hp⟩ := h.paths _ vh
  have uv := h.unique u hu v vh v pred hp.start_mem
  subst u
  obtain ⟨l, first⟩ := List.head?_eq_some_iff.mp hp.first
  rw [first] at mem ⊢
  cases l with
  | nil => exact (nh ((List.mem_singleton.mp mem).symm ▸ vh)).elim
  | cons => simp

end Jackson.Packing
