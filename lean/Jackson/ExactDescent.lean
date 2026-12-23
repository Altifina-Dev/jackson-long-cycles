import Jackson.Statement

/-!
# The minimizing path in §2.2

We store the vertices of P after the new source s. Thus the empty list
represents the singleton s. A prefix t has score A + t.length and its
last vertex sends to x precisely when `Sends G α A t x` holds.
The minimum below ranges over actual paths, sets and targets.
-/

namespace Jackson.ExactDescent
open Finset

variable {V : Type*} {G : V → V → Prop} {W S T J : Finset V}
  {α : V → ℕ} {u v r x y z : V} {d A C : ℕ} {p q l t : List V}

def Start (G : V → V → Prop) (W : Finset V) (α : V → ℕ) (A : ℕ) (p : List V) : Prop :=
  p = [] ∨ ∃ a b, Path G W a b p ∧ α a = A

def Sends (G : V → V → Prop) (α : V → ℕ) (A : ℕ) (p : List V) (x : V) : Prop :=
  p.getLast?.elim (α x = A) (fun w => G w x)

@[simp] theorem sends_nil : Sends G α A [] x ↔ α x = A := Iff.rfl

@[simp] theorem sends_snoc : Sends G α A (p ++ [y]) x ↔ G y x := by
  simp [Sends]

theorem Start.initial (h : Start G W α A p) (hpre : t <+: p) : Start G W α A t := by
  rcases List.eq_nil_or_concat t with hnil | ⟨l,z,hz⟩
  · exact .inl hnil
  rw [List.concat_eq_append] at hz
  subst t
  rcases h with rfl | ⟨a,b,hp,ha⟩
  · simp at hpre
  obtain ⟨q,rfl⟩ := hpre
  rw [List.append_assoc, List.singleton_append] at hp
  exact .inr ⟨a,z,hp.through,ha⟩

theorem Start.extend (h : Start G W α A p) (e : Sends G α A p x)
    (hq : Path G W x y q) (dis : List.Disjoint p q) : Start G W α A (p ++ q) := by
  rcases h with rfl | ⟨a,b,hp,ha⟩
  · exact .inr ⟨x,y,hq,e⟩
  have eb : G b x := by simpa [Sends, hp.last] using e
  exact .inr ⟨a,y,hp.append hq eb dis,ha⟩

theorem charge_lt (ht : Target G W r α d A) : A < d := by
  obtain ⟨a,ha,he⟩ := ht.attains
  obtain ⟨q,hq⟩ := ht.strong a ha r ht.root
  have := ht.fixedEnd (he.symm ▸ ht.pos) hq
  have := hq.positive
  omega

theorem Start.bound (h : Start G W α A p) (ht : Target G W r α d A) :
    A + p.length < 2*d := by
  rcases h with rfl | ⟨a,b,hp,ha⟩
  · have := charge_lt ht
    simp only [List.length_nil]
    omega
  exact ht.freeEnd ha hp

/-- The three conditions of the minimum, including every prefix test in (1). -/
structure Qualifies (G : V → V → Prop) (W : Finset V) (α : V → ℕ) (d A C : ℕ)
    (S : Finset V) (u : V) (p : List V) : Prop where
  sub : S ⊆ W
  strong : Strong G S
  target : u ∈ S
  start : Start G W α A p
  avoids : ∀ a ∈ p, a ∉ S
  cover : ∀ w ∈ W, ∀ b ∈ S, G w b → w ∈ S ∨ w ∈ p
  test : ∀ ⦃t x q⦄, t <+: p → Sends G α A t x → Path G S x u q →
    A + t.length + q.length ≤ d
  extra : C < A → ∀ ⦃x q⦄, 0 < α x → Path G S x u q → α x + q.length ≤ d

def Least (G : V → V → Prop) (W : Finset V) (α : V → ℕ) (d A C : ℕ) (S : Finset V) :=
  ∀ ⦃T v t⦄, Qualifies G W α d A C T v t → S.card ≤ T.card

def Trimmed (G : V → V → Prop) (α : V → ℕ) (A : ℕ) (S : Finset V) (p : List V) :=
  ∃ x ∈ S, Sends G α A p x

theorem initial (ht : Target G W r α d A) (C : ℕ) : Qualifies G W α d A C W r [] := by
  refine ⟨Subset.refl _, ht.strong, ht.root, .inl rfl, by simp,
    fun _ h _ _ _ => .inl h, ?_, fun _ => ht.fixedEnd⟩
  intro t x q hpre e hp
  obtain rfl := List.prefix_nil.mp hpre
  have he := sends_nil.mp e
  simpa only [he, List.length_nil, Nat.add_zero] using ht.fixedEnd (he.symm ▸ ht.pos) hp

variable (h : Qualifies G W α d A C S u p)

include h in
theorem Qualifies.free (ht : Target G W r α d A) (hpre : t <+: p)
    (e : Sends G α A t x) (hq : Path G S x y q) : A + t.length + q.length < 2*d := by
  have dis : List.Disjoint t q := fun a ha hb => h.avoids a (hpre.subset ha) (hq.inside a hb)
  have := ((h.start.initial hpre).extend e (hq.mono h.sub) dis).bound ht
  rw [List.length_append] at this
  omega

include h in
/-- Trim to a shortest prefix still covering all outside parents. -/
theorem Qualifies.trim (ht : Target G W r α d A) :
    ∃ t, t <+: p ∧ Qualifies G W α d A C S u t ∧ Trimmed G α A S t := by
  classical
  have ex : ∃ n : ℕ, ∃ t, t <+: p ∧ Qualifies G W α d A C S u t ∧ t.length = n :=
    ⟨_,p,List.prefix_rfl,h,rfl⟩
  obtain ⟨t,hpre,hq,hlen⟩ := Nat.find_spec ex
  refine ⟨t,hpre,hq,?_⟩
  by_contra hn
  rcases List.eq_nil_or_concat t with rfl | ⟨l,z,he⟩
  · obtain ⟨a,ha,hmax⟩ := ht.attains
    obtain ⟨q,hpath⟩ := ht.strong a ha u (h.sub h.target)
    have miss : ∀ w ∈ q, w ∉ S := by
      apply hpath.propagate (fun w => w ∉ S) (fun hs => hn ⟨a,hs,hmax⟩)
      intro b hb c _ e _ hbs hcs
      exact List.not_mem_nil ((hq.cover b hb c hcs e).resolve_left hbs)
    exact miss u hpath.end_mem h.target
  rw [List.concat_eq_append] at he
  subst t
  have sub := List.prefix_append l [z]
  have keep : Qualifies G W α d A C S u l := by
    refine ⟨hq.sub,hq.strong,hq.target,hq.start.initial sub,
      fun a ha => hq.avoids a (sub.subset ha), ?_,
      fun _ _ _ hs => hq.test (hs.trans sub), hq.extra⟩
    intro w hw b hb e
    refine (hq.cover w hw b hb e).imp_right ?_
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    obtain rfl := List.mem_singleton.mp hm
    exact (hn ⟨b,hb,sends_snoc.mpr e⟩).elim
  have := Nat.find_min' ex ⟨l,sub.trans hpre,keep,rfl⟩
  simp only [List.length_append,List.length_singleton] at hlen
  omega

theorem minimum (ht : Target G W r α d A) (C : ℕ) :
    ∃ S u p, Qualifies G W α d A C S u p ∧ Least G W α d A C S ∧ Trimmed G α A S p := by
  classical
  have ex : ∃ n : ℕ, ∃ S u p, Qualifies G W α d A C S u p ∧ S.card = n :=
    ⟨_,W,r,[],initial ht C,rfl⟩
  obtain ⟨S,u,p,hp,he⟩ := Nat.find_spec ex
  obtain ⟨t,_,hq,trim⟩ := hp.trim ht
  refine ⟨S,u,t,hq,?_,trim⟩
  intro T v l hl
  rw [he]
  exact Nat.find_min' ex ⟨T,v,l,hl,rfl⟩

include h in
/-- Append a last child different from the target and use a source in S minus x. -/
theorem Qualifies.shrink (hx : x ∈ S) (e : Sends G α A p x) (hne : x ≠ u) :
    ∃ T v, T ⊂ S ∧ Qualifies G W α d A C T v (p ++ [x]) := by
  classical
  have hu : u ∈ S.erase x := mem_erase.mpr ⟨hne.symm,h.target⟩
  obtain ⟨T,⟨a,ha⟩,hsub,hs,closed,reach⟩ := exists_source_to G hu
  have sub := hsub.trans (erase_subset _ _)
  have miss : x ∉ T := fun ht => (mem_erase.mp (hsub ht)).1 rfl
  obtain ⟨l,hl⟩ := reach a ha
  obtain ⟨v,hv,dep⟩ := hl.lastDeparture ha hsub
  have fresh : x ∉ p := fun hm => h.avoids x hm hx
  refine ⟨T,v,(ssubset_iff_of_subset sub).mpr ⟨x,hx,miss⟩, sub.trans h.sub,hs,hv,
    h.start.extend e (Path.singleton (h.sub hx)) (by simpa using fresh),?_,?_,?_,?_⟩
  · intro w hw ht
    rcases List.mem_append.mp hw with hm | hm
    · exact h.avoids w hm (sub ht)
    exact miss (List.mem_singleton.mp hm ▸ ht)
  · intro w hw b hb ew
    rcases h.cover w hw b (sub hb) ew with hws | hwp
    · by_cases eq : w = x
      · exact .inr (List.mem_append_right _ (List.mem_singleton.mpr eq))
      exact .inl (closed w (mem_erase.mpr ⟨eq,hws⟩) b hb ew)
    exact .inr (List.mem_append_left _ hwp)
  · intro t z q hpre ez hp
    obtain ⟨q',hq,le⟩ := dep hp
    by_cases small : t.length ≤ p.length
    · have hpre' := List.prefix_of_prefix_length_le hpre (List.prefix_append p [x]) small
      have := h.test hpre' ez (hq.mono (erase_subset _ _))
      omega
    obtain rfl := hpre.eq_of_length_le (by simp; omega)
    have exz := sends_snoc.mp ez
    have nf : x ∉ q' := fun hxq => notMem_erase _ _ (hq.inside _ hxq)
    have := h.test List.prefix_rfl e ((hq.mono (erase_subset _ _)).cons hx exz nf)
    simp only [List.length_append,List.length_cons,List.length_nil] at this ⊢
    omega
  intro hc z q hz hp
  obtain ⟨q',hq,le⟩ := dep hp
  exact (Nat.add_le_add_left le _).trans (h.extra hc hz (hq.mono (erase_subset _ _)))

include h in
theorem Qualifies.only_child (hm : Least G W α d A C S)
    (hx : x ∈ S) (e : Sends G α A p x) : x = u := by
  by_contra hne
  obtain ⟨T,v,sub,hq⟩ := h.shrink hx e hne
  exact (card_lt_card sub).not_ge (hm hq)

include h in
theorem Qualifies.last (hm : Least G W α d A C S) (tr : Trimmed G α A S p) :
    Sends G α A p u := by
  obtain ⟨x,hx,e⟩ := tr
  exact h.only_child hm hx e ▸ e

/-- Count parents in any list of vertices covering the losses at x. -/
theorem degree_loss (wt : Target G W r α d A) (hx : x ∈ S) (sub : S ⊆ W)
    (cover : ∀ w ∈ W, G w x → w ∈ S ∨ w ∈ t) :
    d ≤ (inNeighbors G S x).card + α x + t.length := by
  classical
  have inc : inNeighbors G W x ⊆ inNeighbors G S x ∪ t.toFinset := by
    intro w hw
    obtain ⟨hw,ew⟩ := mem_inNeighbors.mp hw
    exact mem_union.mpr ((cover w hw ew).imp (fun hs => mem_inNeighbors.mpr ⟨hs,ew⟩)
      List.mem_toFinset.mpr)
  have := (card_le_card inc).trans (card_union_le _ _)
  have := List.toFinset_card_le t
  have := wt.degree x (sub hx)
  omega

variable (wt : Target G W r α d A) (hm : Least G W α d A C S) (tr : Trimmed G α A S p)

include h wt in
theorem Qualifies.degree (hx : x ∈ S) :
    d ≤ (inNeighbors G S x).card + (A + p.length) := by
  have := degree_loss wt hx h.sub (fun w hw => h.cover w hw x hx)
  have := wt.max x (h.sub hx)
  omega

include h wt hm in
theorem Qualifies.saved (hx : x ∈ S) (hne : x ≠ u) :
    d + 1 ≤ (inNeighbors G S x).card + (A + p.length) := by
  have hno : ¬ Sends G α A p x := fun e => hne (h.only_child hm hx e)
  have hmax := wt.max x (h.sub hx)
  rcases List.eq_nil_or_concat p with rfl | ⟨l,z,he⟩
  · have := degree_loss wt hx h.sub (fun w hw => h.cover w hw x hx)
    rw [sends_nil] at hno
    omega
  rw [List.concat_eq_append] at he
  subst p
  have cover : ∀ w ∈ W, G w x → w ∈ S ∨ w ∈ l := by
    intro w hw ew
    rcases h.cover w hw x hx ew with hs | hp
    · exact .inl hs
    rcases List.mem_append.mp hp with hl | hz
    · exact .inr hl
    obtain rfl := List.mem_singleton.mp hz
    exact (hno (sends_snoc.mpr ew)).elim
  have := degree_loss wt hx h.sub cover
  simp only [List.length_append, List.length_singleton]
  omega

include h hm tr in
theorem Qualifies.score_lt : A + p.length < d := by
  have := h.test List.prefix_rfl (h.last hm tr) (Path.singleton h.target)
  change A + p.length + 1 ≤ d at this
  omega

include h wt hm tr in
theorem Qualifies.size : 2 ≤ S.card := by
  classical
  have sub : inNeighbors G S u ⊆ S.erase u := by
    intro z hz
    obtain ⟨hz,e⟩ := mem_inNeighbors.mp hz
    refine mem_erase.mpr ⟨?_, hz⟩
    rintro rfl
    exact wt.orient e e
  have := card_le_card sub
  rw [card_erase_of_mem h.target] at this
  have := h.score_lt hm tr
  have := h.degree wt h.target
  omega

include h wt in
/-- The last sender into x accounts for every lost parent of x. If x lost
none, its original charge suffices. -/
theorem Qualifies.parent_alternatives (hx : x ∈ S) :
    (d ≤ (inNeighbors G S x).card + α x) ∨
    ∃ t, t <+: p ∧ Sends G α A t x ∧ d ≤ (inNeighbors G S x).card + A + t.length := by
  by_cases has : ∃ w ∈ p, G w x
  · obtain ⟨s,w,l,he,e,avoid⟩ := last_contact (fun a => G a x) has
    have eq : p = (s ++ [w]) ++ l := by simp [he]
    have cover : ∀ a ∈ W, G a x → a ∈ S ∨ a ∈ s ++ [w] := by
      intro a ha ea
      refine (h.cover a ha x hx ea).imp_right ?_
      intro hp
      rw [eq] at hp
      exact (List.mem_append.mp hp).resolve_right (fun h => avoid a h ea)
    have := degree_loss wt hx h.sub cover
    have := wt.max x (h.sub hx)
    exact .inr ⟨s ++ [w],⟨l,eq.symm⟩,sends_snoc.mpr e,by omega⟩
  have cover : ∀ a ∈ W, G a x → a ∈ S ∨ a ∈ ([] : List V) := by
    intro a ha ea
    exact .inl ((h.cover a ha x hx ea).resolve_right (fun hm => has ⟨a,hm,ea⟩))
  left
  simpa using degree_loss wt hx h.sub cover

include h wt hm tr in
theorem Qualifies.score_bounds (est : RootedEstimate G d C) :
    A ≤ C ∧ A + p.length < 3*C := by
  have hd := h.score_lt hm tr
  have bound : ∀ t, t ≤ d → (A ≤ C → t ≤ d-C) → 2*t + (A+p.length) < 2*d+C := by
    intro t ht ht'
    by_cases hz : t = 0
    · omega
    have cond : ∀ ⦃x q⦄, x ≠ u → Path G S x u q →
        min t q.length ≤ (inNeighbors G S x).card := by
      intro x q _ hp
      rcases h.parent_alternatives wt hp.start_in with he | ⟨l,hpre,e,hl⟩
      · have := wt.max x (h.sub hp.start_in)
        by_cases big : C < A ∧ 0 < α x
        · have := h.extra big.1 big.2 hp
          omega
        by_cases le : A ≤ C
        · have := ht' le
          omega
        omega
      have := h.test hpre e hp
      omega
    obtain ⟨y,q,hq,hl⟩ := est h.strong (h.size wt hm tr) h.target
      (Nat.pos_of_ne_zero hz) ht cond
    have := h.free wt List.prefix_rfl (h.last hm tr) hq
    omega
  have hac : A ≤ C := by
    by_contra hn
    have := bound d le_rfl (fun hle => False.elim (hn hle))
    omega
  have := bound (d-C) (Nat.sub_le _ _) (fun _ => le_rfl)
  omega

include h wt hm tr in
/-- Lemma 2 in the manuscript, with M equal to A plus the number
of vertices of P other than the source. -/
theorem Qualifies.lemma2 (est : RootedEstimate G d C) :
    (∀ x ∈ S, Sends G α A p x ↔ x = u) ∧
    (∀ x ∈ S, x ≠ u → d + 1 ≤ (inNeighbors G S x).card + (A+p.length)) ∧
    A ≤ C ∧ A + p.length < 3*C := by
  refine ⟨fun x hx => ⟨h.only_child hm hx, ?_⟩, fun _ hx => h.saved wt hm hx,
    h.score_bounds wt hm tr est⟩
  rintro rfl
  exact h.last hm tr

variable [DecidableEq V]

include h wt hm tr in
/-- Lemma 3 together with the path bound after entering through y. -/
theorem Qualifies.access : ∃ J y, Access G S J u y d (A+p.length) := by
  obtain ⟨J,y,hj,hs,hstr,hy,ho,send,only,avoid,after⟩ :=
    exists_access h.strong h.target (h.size wt hm tr)
  refine ⟨J,y,hj,hs,hstr,hy,ho,send,only,after,?_⟩
  intro v t hp
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hp.first
  obtain ⟨q,hq⟩ := h.strong u h.target y hy
  have sub : insert y J ⊆ S := insert_subset_iff.mpr ⟨hy,hs.trans (erase_subset _ _)⟩
  have dis : List.Disjoint q l := by
    intro w hw hl
    have := mem_insert.mp (hp.inside w (.tail _ hl))
    exact avoid q hq w hw (this.resolve_left fun he =>
      (List.nodup_cons.mp hp.nodup).1 (he ▸ hl))
  have := h.free wt List.prefix_rfl (h.last hm tr) (hq.continueTo (hp.mono sub) dis)
  have := hq.positive
  simp only [List.length_append, List.length_cons] at *
  omega

include h wt in
theorem Qualifies.roots (a : Access G S J u y d (A+p.length)) :
    ∃ v ∈ J, ∃ w ∈ J, Departure G J S v u ∧ Departure G J W w r ∧
    ∀ z ∈ J, (inNeighbors G J z).card < d-1 →
      (∀ q, Path G J z v q → q.length ≤ d) ∨ (∀ q, Path G J z w q → q.length ≤ d) := by
  obtain ⟨v,hv,dv⟩ := h.strong.lastDeparture a.nonempty a.in_S h.target
  obtain ⟨w,hw,dw⟩ := wt.strong.lastDeparture a.nonempty (a.in_S.trans h.sub) wt.root
  refine ⟨v,hv,w,hw,dv,dw,?_⟩
  intro z hz small
  rcases h.parent_alternatives wt (a.in_S hz) with hdeg | ⟨t,hpre,e,_⟩
  · have := inDegree_loss G y a.only hz
    have pos : 0 < α z := by omega
    right
    intro q hq
    obtain ⟨l,hl,len⟩ := dw hq
    have := wt.fixedEnd pos hl
    omega
  left
  intro q hq
  obtain ⟨l,hl,len⟩ := dv hq
  have := h.test hpre e hl
  omega

/-- Equation (2), the two roots and the prescribed end all use the same path P. -/
theorem reversed {k : ℕ} (ht : Target G W r α (k+1) A)
    (hp : Qualifies G W α (k+1) A C S u p) (least : Least G W α (k+1) A C S)
    (a : Access G S J u y (k+1) (A+p.length)) : Window (flip G) J k (A+p.length) := by
  refine ⟨fun _ _ e => ht.orient e, ?_, Nat.add_pos_left ht.pos _, ?_, ?_, ?_, ?_⟩
  · intro x hx z hz
    obtain ⟨_,hq⟩ := a.strong z hz x hx
    exact ⟨_,hq.reverse⟩
  · intro x hx
    have := hp.saved ht least (a.in_S hx) (mem_erase.mp (a.sub hx)).1
    have := inDegree_loss G y a.only hx
    change k+1 ≤ (inNeighbors G J x).card + (A+p.length)
    omega
  · obtain ⟨x,hx,e⟩ := a.sends
    refine ⟨x,hx,?_⟩
    intro z l hl
    have := a.from_child e hl.reverse
    simp only [List.length_reverse] at this
    omega
  · obtain ⟨v,hv,w,hw,_,_,roots⟩ := hp.roots ht a
    refine ⟨v,hv,w,hw,?_⟩
    intro z hz small
    rcases roots z hz small with b | b
    · exact .inl (fun q hq => by simpa using b _ hq.reverse)
    · exact .inr (fun q hq => by simpa using b _ hq.reverse)
  · intro q hc
    have := a.ceiling hc.reverse
    simp only [List.length_reverse] at this
    omega

end Jackson.ExactDescent
