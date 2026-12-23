import Jackson.RootedLocate

/-!
# Combining the approach and the exit

An approach to H and an exit from B can pay for q,y,x after the greedy
deletion. For the long-path assertion H is all of B. The initial approach
uses only one edge and the extra position comes after the exit.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B H : Finset V}
variable {r x y z q t v : V} {D n C δ : ℕ} {l : List V}

theorem Block.no_entrance (h : Block G S B r x y z D n C)
    (sub : H ⊆ B) (allow : Allowed G H r x y q D)
    (hδ : δ ≤ 1) (start : orderTo G H t q + 3 ≤ D)
    (child : δ = 0 → ∀ v ∈ H, G r v → orderTo G H v q + 3 ≤ D)
    (enter : Entrance G (insert r B) H r t l) (len : 2 + 3 * δ ≤ l.length)
    (hv : v ∈ fieldSet S r x) (hno : v ∉ B) (e : G q v) (extra : δ = 0 → v ≠ y) :
    False := by
  have his : insert r B ⊆ S := Finset.insert_subset_iff.mpr ⟨h.root, h.inS⟩
  have hix : x ∉ insert r B := fun hm => (Finset.mem_insert.mp hm).elim h.distinct h.noX
  obtain ⟨k, hk⟩ := h.exit_path hv hno
  have hlen : 2 ≤ k.length + δ := by
    by_cases hd : δ = 0
    · have := hk.two_vertices (extra hd)
      omega
    have := hk.positive
    omega
  have hks : fieldSet S r x \ B ⊆ S :=
    fun _ hm => (mem_field.mp (Finset.mem_sdiff.mp hm).1).1
  apply h.toProfile.no_greedy (sub.trans h.sub) allow enter.target hδ start child
  intro P hp J hj hqj
  have off : ∀ a ∈ P ++ [q], a ∉ J := by
    intro a ha hm
    rcases List.mem_append.mp ha with hm' | hm'
    · exact (Finset.mem_sdiff.mp (hj hm)).2 (List.mem_toFinset.mpr hm')
    exact hqj (List.mem_singleton.mp hm' ▸ hm)
  have htj := off _ hp.start_mem
  obtain ⟨p, he⟩ := List.head?_eq_some_iff.mp hp.first
  have hp' : Path G H t q (t :: p) := he ▸ hp
  have hsub : H ⊆ insert r B := fun _ h => Finset.mem_insert_of_mem (sub h)
  have hd : List.Disjoint l p := by
    intro a ha hm
    have het := enter.only a ha (hp'.inside a (.tail _ hm))
    exact hp'.nodup.notMem (het ▸ hm)
  have hq := enter.toPath.continueTo (hp'.mono hsub) hd
  have missq : ∀ a ∈ l ++ p, a ∉ J := by
    intro a ha hm
    rcases List.mem_append.mp ha with hl | hmem
    · have he := enter.only a hl (Finset.mem_sdiff.mp (hj hm)).1
      exact htj (he ▸ hm)
    exact off a (he.symm ▸ (show a ∈ t :: p from .tail _ hmem)) hm
  have hdk : List.Disjoint (l ++ p) k := by
    intro a ha hm
    obtain ⟨hf, hb⟩ := Finset.mem_sdiff.mp (hk.inside a hm)
    exact (Finset.mem_insert.mp (hq.inside a ha)).elim (mem_field.mp hf).2.1 hb
  have hy := (hq.mono his).append (hk.mono hks) e hdk
  have missy : ∀ a ∈ (l ++ p) ++ k, a ∉ J := by
    intro a ha hm
    rcases List.mem_append.mp ha with hl | hl
    · exact missq a hl hm
    exact (Finset.mem_sdiff.mp (hk.inside a hl)).2 (sub (Finset.mem_sdiff.mp (hj hm)).1)
  have hnx : x ∉ (l ++ p) ++ k := by
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hix (hq.inside x hm)
    exact (mem_field.mp (Finset.mem_sdiff.mp (hk.inside x hm)).1).2.2 rfl
  have hx := hy.snoc h.parent h.toProfile.left_parent.2 hnx
  refine ⟨⟨_, hq.mono his, missq, ?_⟩, ⟨_, hy, missy, ?_⟩, ⟨_, hx, ?_, ?_⟩⟩
  · rw [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · intro a ha hm
    rcases List.mem_append.mp ha with hl | hl
    · exact missy a hl hm
    exact h.noX (List.mem_singleton.mp hl ▸ sub (Finset.mem_sdiff.mp (hj hm)).1)
  simp only [List.length_append, List.length_singleton]
  omega

theorem Block.long_to_exit (h : Block G S B r x y z D n C)
    (hq : q ∈ B) (hv : v ∈ fieldSet S r x) (hno : v ∉ B) (hvy : v ≠ y) (e : G q v) :
    ∃ p, Path G (insert r B) r q p ∧ D ≤ p.length + 1 := by
  by_contra hn
  have child : ∀ t ∈ B, G r t → orderTo G B t q + 3 ≤ D := by
    intro t ht et
    obtain ⟨p, hp, he, _⟩ := order_spec (h.strongB t ht q hq)
    have hsub : B ⊆ insert r B := fun _ h => Finset.mem_insert_of_mem h
    have hno : r ∉ p := fun hm => h.noR (hp.inside r hm)
    have hp' := (hp.mono hsub).cons (Finset.mem_insert_self _ _) et hno
    have hlen : ¬ D ≤ (r :: p).length + 1 := fun hle => hn ⟨_, hp', hle⟩
    rw [List.length_cons] at hlen
    omega
  obtain ⟨c, hc, hlen⟩ := h.cycle
  obtain ⟨t, ht, htb⟩ := h.hits hc hlen
  obtain ⟨_, _, hp, _⟩ := hc
  have e' := (mem_outNeighbors.mp (hp.inside t ht)).2
  have hne : t ≠ r := fun he => h.noR (he ▸ htb)
  have enter : Entrance G (insert r B) B r t [r, t] := by
    refine ⟨(Path.singleton (Finset.mem_insert_self _ _)).snoc
      (Finset.mem_insert_of_mem htb) e' (by simp [hne]), htb, ?_⟩
    intro a ha hb
    exact List.mem_singleton.mp ((List.mem_cons.mp ha).resolve_left (fun e => h.noR (e ▸ hb)))
  exact h.no_entrance (fun _ hm => hm) (h.allowed hq ⟨v, hv, hno, e⟩)
    (δ := 0) (by decide) (child t htb e') (fun _ => child) enter (by simp)
    hv hno e (fun _ => hvy)

end Jackson.Rooted
