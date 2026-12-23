import Jackson.RootedInitial

/-! Paths starting at r in the auxiliary graph of §5.4. The only possible
new passage uses x. Reach its substitute by going from t to y outside B,
continuing to x if its own outgoing arc is needed. -/

namespace Jackson.Rooted

open Finset

variable {V : Type*} {G : V → V → Prop} {S B T : Finset V}
    {r x y z t a b u v : V} {D n C : ℕ} {p : List V}

def merge (G : V → V → Prop) (x y a b : V) : V → V → Prop :=
  fun i j => ((G i j ∨ i = x ∧ G y j) ∧ j ≠ x) ∨ (i = a ∨ i = b) ∧ j = x

theorem merge_old (hp : Path (merge G x y a b) T u v p) (hno : x ∉ p) :
    Path G T u v p := by
  refine { hp with chain := hp.chain.imp_of_mem_imp ?_ }
  intro i j hi hj e
  have old := (e.resolve_right (fun h => hno (h.2 ▸ hj))).1
  exact old.resolve_right (fun h => hno (h.1 ▸ hi))

variable [DecidableEq V]

private theorem Block.substitute (h : Block G S B r x y z D n C)
    (ht : t ∈ fieldSet S r x) (hoff : t ∉ B) {w : V} (choice : w = x ∨ w = y) :
    ∃ q, Path G S t w q ∧ ∀ i ∈ q, i ∈ insert r (insert x B) → i = x := by
  obtain ⟨q, hq⟩ := h.exit_path ht hoff
  have sub : fieldSet S r x \ B ⊆ S := by
    intro i hi
    exact (mem_field.mp (mem_sdiff.mp hi).1).1
  have fresh : x ∉ q := fun hx => (mem_field.mp (mem_sdiff.mp (hq.inside _ hx)).1).2.2 rfl
  have avoid : ∀ i ∈ q, i ∉ insert r (insert x B) := by
    intro i hi mem
    obtain ⟨field, away⟩ := mem_sdiff.mp (hq.inside i hi)
    obtain ⟨_, ir, ix⟩ := mem_field.mp field
    exact away ((mem_insert.mp ((mem_insert.mp mem).resolve_left ir)).resolve_left ix)
  rcases choice with rfl | rfl
  · refine ⟨_, (hq.mono sub).snoc h.parent h.toProfile.left_parent.2 fresh, ?_⟩
    intro i hi hm
    exact List.mem_singleton.mp ((List.mem_append.mp hi).resolve_left (fun h => avoid i h hm))
  exact ⟨q, hq.mono sub, fun i hi hm => (avoid i hi hm).elim⟩

/-- Every path from the root lifts without losing a vertex, whether it
ends at x, continues along an arc of x or uses a child of y. -/
theorem Block.merge_lift (h : Block G S B r x y z D n C)
    (ht : t ∈ fieldSet S r x) (hoff : t ∉ B) (ha : G a t) (hb : G b t)
    (hp : Path (merge G x y a b) (insert r (insert x B)) r v p) :
    ∃ w q, Path G S r w q ∧ p.length ≤ q.length := by
  have sub : insert r (insert x B) ⊆ S :=
    insert_subset_iff.mpr ⟨h.root, insert_subset_iff.mpr ⟨h.parent, h.inS⟩⟩
  by_cases hit : x ∈ p
  case neg => exact ⟨_, _, (merge_old hp hit).mono sub, le_rfl⟩
  obtain ⟨l, f, rfl⟩ := List.append_of_mem hit
  obtain ⟨i, q, eq, left, e, off⟩ := hp.through.unsnoc h.distinct.symm
  have lq := List.append_cancel_right eq
  subst q
  have old := (merge_old left off).mono sub
  have src : i = a ∨ i = b := (e.resolve_left (fun h => h.2 rfl)).1
  have send : G i t := src.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  have fresh := (List.nodup_cons.mp hp.suffix.nodup).1
  have lift : ∀ w, w = x ∨ w = y →
      ∃ q, Path G S r w q ∧ l.length + 1 ≤ q.length ∧ List.Disjoint q f := by
    intro w choice
    obtain ⟨m, hm, outside⟩ := h.substitute ht hoff choice
    have dis : List.Disjoint l m :=
      fun j jl jm => off (outside j jm (left.inside _ jl) ▸ jl)
    refine ⟨_, old.append hm send dis, ?_, ?_⟩
    · have := hm.positive
      rw [List.length_append]
      omega
    intro j hj jf
    rcases List.mem_append.mp hj with jl | jm
    · exact (List.nodup_append'.mp hp.nodup).2.2 jl (.tail _ jf)
    exact fresh (outside j jm (hp.suffix.inside _ (.tail _ jf)) ▸ jf)
  cases f with
  | nil =>
    obtain ⟨m, path, len, _⟩ := lift y (.inr rfl)
    exact ⟨_, _, path, by simpa using len⟩
  | cons j f =>
    have next := (List.isChain_cons_cons.mp hp.suffix.chain).1
    have jx : j ≠ x := fun eq => fresh (eq ▸ List.mem_cons_self)
    have link : ∃ w, (w = x ∨ w = y) ∧ G w j := by
      rcases (next.resolve_right (fun h => jx h.2)).1 with arc | ⟨_, arc⟩
      · exact ⟨x, .inl rfl, arc⟩
      exact ⟨y, .inr rfl, arc⟩
    obtain ⟨w, choice, arc⟩ := link
    obtain ⟨m, path, len, sep⟩ := lift w choice
    have tail := (merge_old (Path.suffix (p := [x]) hp.suffix) fresh).mono sub
    refine ⟨_, _, path.append tail arc sep, ?_⟩
    simp only [List.length_append, List.length_cons]
    omega

end Jackson.Rooted
