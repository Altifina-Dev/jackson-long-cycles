import Jackson.JoinProfile

/-! The spanning cycle and near-spanning paths in Proposition 15.
For distinct prescribed groups, use the first vertex of the terminal
group and the last vertex of the initial group as one auxiliary vertex.
Opening there reverses the identification. -/

namespace Jackson

open Finset Joining Packing
open scoped Classical

variable {V : Type*} [DecidableEq V] {D : V → V → Prop}
    {K H B I X S U T A : Finset V} {s f : V → V} {k c E : ℕ} {a b x u v : V}

namespace Joining

theorem Span.turn (h : Span D T) (st : x ∈ T) :
    ∃ b p, Path D T x b p ∧ D b x ∧ p.toFinset = T := by
  obtain ⟨p, ⟨a, b, path, close⟩, eq⟩ := h
  have mem : x ∈ p := List.mem_toFinset.mp (by rwa [eq])
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp mem
  by_cases nil : l = []
  · subst l
    have xa : x = a := by simpa using path.first
    subst a
    exact ⟨_, _, path, close, eq⟩
  have start : Path D T a (l.getLast nil) l := by
    refine ⟨(List.nodup_append.mp path.nodup).1, path.chain.left_of_append,
      fun z hz => path.inside z (List.mem_append_left _ hz), ?_,
      List.getLast?_eq_some_getLast nil⟩
    have := path.first
    rwa [List.head?_append_of_ne_nil _ nil] at this
  have link := (List.isChain_append.mp path.chain).2.2 (l.getLast nil)
    (by simp [List.getLast?_eq_some_getLast nil]) x (by simp)
  have sep := (List.nodup_append'.mp path.nodup).2.2.symm
  exact ⟨_, _, path.suffix.append start close sep, link,
    by rwa [List.toFinset_append, union_comm, ← List.toFinset_append]⟩

def block (B : Finset V) (s : V → V) (x : V) := if x ∈ B then [x, s x] else [x]
def tip (B : Finset V) (s : V → V) (x : V) := if x ∈ B then s x else x

theorem mem_block : u ∈ block B s a ↔ u = a ∨ a ∈ B ∧ u = s a := by
  by_cases h : a ∈ B <;> simp [block, h]

theorem blocks (h : Base D K H B s) : Family D K H (block B s) (tip B s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x xh
    by_cases xb : x ∈ B
    · obtain ⟨xp, nh⟩ := mem_sdiff.mp (h.partner xb)
      have ne : s x ≠ x := fun eq => nh (eq.symm ▸ xh)
      rw [block, tip, ite_eq_left xb, ite_eq_left xb]
      exact (Path.singleton (h.starts xh)).snoc xp (h.edge x xb) (by simp [ne])
    simpa [block, tip, xb] using Path.singleton (G := D) (h.starts xh)
  · intro x xh y yh ne z zx zy
    rcases mem_block.mp zx with rfl | ⟨xb, eq⟩
    · rcases mem_block.mp zy with eq | ⟨yb, eq⟩
      · exact ne eq
      exact (mem_sdiff.mp (h.partner yb)).2 (eq ▸ xh)
    rcases mem_block.mp zy with eq' | ⟨yb, eq'⟩
    · exact (mem_sdiff.mp (h.partner xb)).2 ((eq'.symm.trans eq) ▸ yh)
    exact ne (h.inj xb yb (eq.symm.trans eq'))
  · intro z zk
    by_cases zh : z ∈ H
    · exact ⟨z, zh, mem_block.mpr (.inl rfl)⟩
    have mem : z ∈ B.image s := by rw [h.mates]; exact mem_sdiff.mpr ⟨zk, zh⟩
    obtain ⟨x, xb, eq⟩ := mem_image.mp mem
    exact ⟨x, h.paired xb, mem_block.mpr (.inr ⟨xb, eq.symm⟩)⟩

theorem block_support {p : List V} (h : Base D K H B s) (eq : p.toFinset = H) :
    (p.flatMap (block B s)).toFinset = K := by
  ext z
  rw [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨x, xp, zx⟩
    exact ((blocks h).paths x (by rw [← eq]; exact List.mem_toFinset.mpr xp)).inside _ zx
  intro zk
  obtain ⟨x, xh, zx⟩ := (blocks h).cover _ zk
  exact ⟨x, List.mem_toFinset.mp (by rwa [eq]), zx⟩

end Joining

namespace GroupProfile

private theorem base_span (h : GroupProfile D K H B s k E) (ho : Oriented D) :
    Span (Steps D (tip B s)) H := by
  have lay : Layout D K H B H ∅ (tip B s) (threshold H B k) E := by
    refine ⟨Subset.rfl, fun x _ xb => by simp [tip, xb], ?_,
      (blocks h.base).inj, by simp, by simp, by simp, by simp⟩
    intro x _ xb
    simpa [tip, xb] using And.intro (h.base.partner xb) (h.base.edge x xb)
  simpa using h.span ho lay

theorem circuit (h : GroupProfile D K H B s k E) (ho : Oriented D) :
    ∃ p, Cycle D K p ∧ p.length = K.card := by
  obtain ⟨p, hp, eq⟩ := (blocks h.base).cycle (h.base_span ho) Subset.rfl
  exact ⟨_, hp, eq.symm⟩

theorem back (h : GroupProfile D K H B s k E) (ho : Oriented D) (ha : a ∈ B) :
    ∃ p, Path D K (s a) a p ∧ p.length = K.card := by
  obtain ⟨b, p, hp, e, eq⟩ := (h.base_span ho).turn (h.base.paired ha)
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  have main := (blocks h.base).expand_path hp
  have cover := block_support h.base eq
  have front : block B s a = [a, s a] := by simp [block, ha]
  rw [List.flatMap_cons, front, List.cons_append, List.cons_append, List.nil_append] at main cover
  have rest : Path D K (s a) (tip B s b) (s a :: l.flatMap (block B s)) :=
    Path.suffix (p := [a]) main
  have fresh := (List.nodup_cons.mp main.nodup).1
  have full := rest.snoc (h.base.starts (h.base.paired ha)) e fresh
  refine ⟨_, full, ?_⟩
  rw [← List.toFinset_card_of_nodup full.nodup, List.toFinset_append, union_comm]
  simpa [insert_comm] using congrArg Finset.card cover

theorem tip_bound (h : GroupProfile D K H B s k E) (ha : a ∈ H) :
    threshold H B k ≤ (outNeighbors D (targets H B) (tip B s a)).card := by
  have hit : tip B s a ∈ K \ B := by
    by_cases ab : a ∈ B
    · rw [tip, ite_eq_left ab]
      exact sdiff_subset_sdiff_right _ h.base.paired (h.base.partner ab)
    rw [tip, ite_eq_right ab]
    exact mem_sdiff.mpr ⟨h.base.starts ha, ab⟩
  rcases h.kind with ⟨eq, _, large⟩ | ⟨large, _, _⟩
  · rw [threshold, targets, ite_eq_left eq, ite_eq_left eq, ← eq]
    have := h.floor _ hit
    rw [← eq] at this
    omega
  have ne : H ≠ B := by intro eq; simp [eq] at large
  rw [threshold, targets, ite_eq_right ne, ite_eq_right ne]
  have a₁ := h.drop_pairs hit
  have a₂ := h.cap
  have a₃ := h.base.size
  have a₄ := card_sdiff_add_card_eq_card h.base.paired
  omega

private theorem identified (h : GroupProfile D K H B s k E) (ho : Oriented D)
    (pos : 1 ≤ E) (ha : a ∈ H) (hb : b ∈ H) (ne : a ≠ b) :
    Span (Steps D (Function.update (tip B s) b (tip B s a))) (H.erase a) := by
  let I := H \ {a, b}
  let g := Function.update (tip B s) b (tip B s a)
  have sub : I ⊆ H := sdiff_subset
  have same : ∀ x ∈ I, g x = tip B s x := by
    intro x hx
    have neq : x ≠ b := fun e => (mem_sdiff.mp hx).2 (by simp [e])
    exact Function.update_of_ne neq _ _
  have miss : H \ I ⊆ {a, b} := by
    intro x hx
    obtain ⟨xh, xi⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun no => xi (mem_sdiff.mpr ⟨xh, no⟩)
  have lay : Layout D K H B I {b} g (threshold H B k) E := by
    refine ⟨sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx xb
      rw [same _ hx, tip, ite_eq_right xb]
    · intro x hx xb
      rw [same _ hx, tip, ite_eq_left xb]
      exact ⟨h.base.partner xb, h.base.edge _ xb⟩
    · intro x hx y hy eq
      rw [same _ hx, same _ hy] at eq
      exact (blocks h.base).inj (sub hx) (sub hy) eq
    · have := (card_le_card miss).trans card_le_two
      omega
    · rw [card_singleton]
      omega
    · simp [I]
    · intro x hx
      have xb := mem_singleton.mp hx
      subst x
      exact ⟨hb, by simpa [g] using h.tip_bound ha⟩
  have eq : I ∪ {b} = H.erase a := by
    ext z
    simp only [I, mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase]
    grind
  rw [← eq]
  exact h.span ho lay

private theorem open_identification (ha : a ∈ H) (hb : b ∈ H) (ne : a ≠ b)
    (cyc : Span (Steps D (Function.update f b (f a))) (H.erase a)) :
    ∃ l : List V, Path (Steps D f) H a b (a :: (l ++ [b])) ∧
      (a :: (l ++ [b])).toFinset = H := by
  obtain ⟨y, p, hp, e, eq⟩ := cyc.turn (mem_erase.mpr ⟨Ne.symm ne, hb⟩)
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  have cover : (a :: (l ++ [b])).toFinset = H := by
    rw [List.toFinset_cons, List.toFinset_append, union_comm]
    rw [List.toFinset_cons] at eq
    simpa [← eq] using insert_erase ha
  refine ⟨l, ?_, cover⟩
  cases l with
  | nil =>
    have by' : b = y := by simpa using hp.last
    subst y
    have edge : Steps D f a b := by simpa [Steps] using e
    exact (Path.singleton ha).snoc hb edge (by simp [Ne.symm ne])
  | cons z r =>
    have rest := Path.suffix (p := [b]) hp
    have missing := (List.nodup_cons.mp hp.nodup).1
    have free : ∀ x ∈ z :: r, x ≠ b := fun x hx eq => missing (eq ▸ hx)
    have mid : Path (Steps D f) H z y (z :: r) :=
      { rest.mono (erase_subset _ _) with chain := rest.chain.imp_of_mem_imp (by
          intro i j hi _ edge
          simpa only [Steps, Function.update_of_ne (free i hi)] using edge) }
    have first : Steps D f a z := by
      simpa [Steps] using (List.isChain_cons_cons.mp hp.chain).1
    have last : Steps D f y b := by
      simpa only [Steps, Function.update_of_ne (free _ rest.end_mem)] using e
    have step := mid.snoc hb last missing
    apply step.cons ha first
    intro m
    rcases List.mem_append.mp m with h | h
    · exact (mem_erase.mp (rest.inside _ h)).1 rfl
    exact ne (List.mem_singleton.mp h)

private theorem split_block (hu : u = a ∨ a ∈ B ∧ u = s a) :
    ∃ l r : List V, block B s a = l ++ u :: r ∧ l.length ≤ 1 ∧ r.length ≤ 1 := by
  rcases hu with rfl | ⟨ab, rfl⟩
  · by_cases ab : u ∈ B
    · exact ⟨[], [s u], by simp [block, ab], by simp, by simp⟩
    exact ⟨[], [], by simp [block, ab], by simp, by simp⟩
  exact ⟨[a], [], by simp [block, ab], by simp, by simp⟩

/-- Opening the two identified blocks and cutting at the desired vertices
omits at most one vertex of each of the two groups. -/
theorem different (h : GroupProfile D K H B s k E) (ho : Oriented D) (pos : 1 ≤ E)
    (ha : a ∈ H) (hb : b ∈ H) (ne : a ≠ b)
    (hu : u = a ∨ a ∈ B ∧ u = s a) (hv : v = b ∨ b ∈ B ∧ v = s b) :
    ∃ p, Path D K u v p ∧ K.card ≤ p.length + 2 := by
  obtain ⟨l, hp, eq⟩ := open_identification ha hb ne (h.identified ho pos ha hb ne)
  have main := (blocks h.base).expand_path hp
  have cover := block_support h.base eq
  have size := List.toFinset_card_of_nodup main.nodup
  rw [cover] at size
  obtain ⟨l₁, r₁, start, short, _⟩ := split_block hu
  obtain ⟨l₂, r₂, finish, _, small⟩ := split_block hv
  let t := r₁ ++ l.flatMap (block B s) ++ l₂
  have form : (a :: (l ++ [b])).flatMap (block B s) = l₁ ++ u :: (t ++ v :: r₂) := by
    simp [List.flatMap_append, start, finish, t]
  rw [form] at size main
  have cut := main.suffix
  have cut' : Path D K u (tip B s b) ((u :: t) ++ v :: r₂) := cut
  refine ⟨_, cut'.through, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at size ⊢
  omega

end GroupProfile
end Jackson
