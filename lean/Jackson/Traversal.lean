import Jackson.Departure

/-! Enter a cycle for the first time and traverse all its vertices. -/
namespace Jackson

variable {V : Type*} {G : V → V → Prop} {S T : Finset V} {x y z : V} {p q : List V}

theorem Cycle.reverse (hc : Cycle G S q) : Cycle (flip G) S q.reverse := by
  obtain ⟨a,b,hp,e⟩ := hc
  exact ⟨b,a,hp.reverse,e⟩

theorem Cycle.restrict (hc : Cycle G S q) (sub : ∀ a ∈ q, a ∈ T) : Cycle G T q := by
  obtain ⟨a,b,hp,e⟩ := hc
  exact ⟨a,b,{ hp with inside := sub },e⟩

theorem Cycle.openAt (hc : Cycle G S q) (hz : z ∈ q) :
    ∃ b l, Path G S z b l ∧ q.length = l.length := by
  obtain ⟨a,b,hp,e⟩ := hc
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hz
  by_cases he : s = []
  · subst s
    exact ⟨b, _, hp.suffix, rfl⟩
  obtain ⟨l,c,rfl⟩ := (List.eq_nil_or_concat s).resolve_left he
  rw [List.concat_eq_append] at hp ⊢
  have hpre : Path G S a c (l ++ [c]) := by
    refine ⟨(List.nodup_append.mp hp.nodup).1, hp.chain.left_of_append,
      fun v hv => hp.inside v (List.mem_append_left _ hv), ?_, by simp⟩
    have := hp.first
    rwa [List.head?_append_of_ne_nil _ (by simp)] at this
  have hd := (List.nodup_append'.mp hp.nodup).2.2.symm
  exact ⟨c, _, hp.suffix.append hpre e hd, by simp only [List.length_append, Nat.add_comm]⟩

theorem Path.through_cycle (hp : Path G S x y p) (hc : Cycle G S q) (hy : y ∈ q) :
    ∃ z l, Path G S x z l ∧ q.length ≤ l.length := by
  classical
  have sub : q.toFinset ⊆ S := by
    obtain ⟨_,_,hq,_⟩ := hc
    exact fun a ha => hq.inside a (List.mem_toFinset.mp ha)
  obtain ⟨v,hv,dep⟩ := hp.reverse.lastDeparture (List.mem_toFinset.mpr hy) sub
  have c := hc.restrict (T := q.toFinset) (fun _ h => List.mem_toFinset.mpr h)
  obtain ⟨z,l,hl,he⟩ := c.openAt (List.mem_toFinset.mp hv)
  obtain ⟨r, hr, hle⟩ := dep hl.reverse
  exact ⟨z,_,hr.reverse,by simpa [he] using hle⟩

theorem Strong.through_cycle (hs : Strong G S) (hx : x ∈ S) (hc : Cycle G S q) :
    ∃ z l, Path G S x z l ∧ q.length ≤ l.length := by
  obtain ⟨a,b,hq,e⟩ := hc
  obtain ⟨p,hp⟩ := hs x hx a hq.start_in
  exact hp.through_cycle ⟨a,b,hq,e⟩ hq.start_mem

end Jackson
