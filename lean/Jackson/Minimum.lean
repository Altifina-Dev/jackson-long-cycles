import Jackson.Regular
import Jackson.Descent

/-!
The two-class minimum in Section 3. The first class is expressed without
choosing a weak component. A witness vertex is required to lie in no
isolated regular set. This lets the minimum choose the component itself.
-/

namespace Jackson.Circle

open Finset
open scoped Classical

variable {V : Type*} {G : V → V → Prop} {S T Z : Finset V}
  {x y z v : V} {p q : List V} {d w k : ℕ} {α β : V → ℕ}

def Closed (G : V → V → Prop) (S T : Finset V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ S, G x y → y ∈ T

theorem Closed.along (h : Closed G S T) (hp : Path G S x y p) (hx : x ∈ T) :
    ∀ z ∈ p, z ∈ T :=
  hp.propagate (· ∈ T) hx fun a _ b hb e _ ha => h a ha b hb e

theorem Closed.keep (h : Closed G S T) (hp : Path G S x y p) (hx : x ∈ T) :
    Path G T x y p :=
  { hp with inside := h.along hp hx }

theorem Closed.avoid (h : Closed G S T) (hp : Path G S x y p) (hy : y ∉ T) :
    ∀ z ∈ p, z ∉ T := by
  intro z hz
  exact hp.reverse.propagate (fun w => w ∉ T) hy
    (fun a ha b _ e _ hna hb => hna (h b hb a ha e)) z (List.mem_reverse.mpr hz)

theorem Closed.out_le (h : Closed G S T) (hx : x ∈ T) :
    (outNeighbors G S x).card ≤ (outNeighbors G T x).card := by
  apply card_le_card
  intro y hy
  obtain ⟨hy, e⟩ := mem_outNeighbors.mp hy
  exact mem_outNeighbors.mpr ⟨h x hx y hy e, e⟩

theorem Closed.trans (h : Closed G S T) (g : Closed G T Z) (hs : Z ⊆ T) :
    Closed G S Z :=
  fun a ha b hb e => g a ha b (h a (hs ha) b hb e) e

/-- Conditions that must survive each passage to a smaller graph. -/
structure Charged (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d : ℕ) : Prop where
  starts : ∀ x ∈ S, ∃ a p, 0 < α a ∧ Path G S a x p
  stops : ∀ x ∈ S, ∃ b p, 0 < β b ∧ Path G S x b p
  cycle : ∀ ⦃p⦄, Cycle G S p → p.length ≤ 2*d
  test : ∀ ⦃x y p⦄, Path G S x y p → 0 < α x → 0 < β y →
    α x + p.length + β y ≤ 2*d + 1
  indegree : ∀ x ∈ S, d ≤ (inNeighbors G S x).card + α x
  outdegree : ∀ x ∈ S, β x < 2 → d ≤ (outNeighbors G S x).card + β x

def Full (G : V → V → Prop) (S : Finset V) (β : V → ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ S, d ≤ (outNeighbors G S x).card + β x

def Covered (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d : ℕ) (x : V) : Prop :=
  ∃ T k, x ∈ T ∧ T ⊆ S ∧ Closed G S T ∧ Closed (flip G) S T ∧ Regular G T α β d k

def First (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d : ℕ) : Prop :=
  Full G S β d ∧ ∃ x ∈ S, ¬ Covered G S α β d x

structure Second (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d : ℕ) (v : V) :
    Prop where
  root : v ∈ S
  reach : ∀ x ∈ S, ∃ p, Path G S x v p
  full : β v = 2
  cap : ∀ x ∈ S, β x ≤ 2
  bound : ∀ ⦃x p⦄, Path G S x v p → 0 < α x → α x + p.length ≤ d

def Candidate (G : V → V → Prop) (S : Finset V) (α β : V → ℕ) (d : ℕ) : Prop :=
  Charged G S α β d ∧ (First G S α β d ∨ ∃ v, Second G S α β d v)

def Minimum (G : V → V → Prop) (d w : ℕ) : Prop :=
  ∀ ⦃S α β⦄, Candidate G S α β d → w ≤ S.card

theorem minimum_exists (h : Candidate G S α β d) :
    ∃ T a b, Candidate G T a b d ∧ Minimum G d T.card := by
  have hex : ∃ n : ℕ, ∃ T a b, Candidate G T a b d ∧ T.card = n :=
    ⟨_, S, α, β, h, rfl⟩
  obtain ⟨T, a, b, good, he⟩ := Nat.find_spec hex
  refine ⟨T, a, b, good, ?_⟩
  intro U u v hu
  rw [he]
  exact Nat.find_min' hex ⟨U, u, v, hu, rfl⟩

theorem cycle_mono (h : T ⊆ S) (hc : Cycle G T p) : Cycle G S p := by
  obtain ⟨x, y, hp, e⟩ := hc
  exact ⟨x, y, hp.mono h, e⟩

theorem ancestors_closed (G : V → V → Prop) (S : Finset V) (v : V) :
    Closed (flip G) S (ancestors G S v) :=
  fun _ hz _ hx e => parent_mem_ancestors hx hz e

/-- The order bound on ancestors of a low-score vertex. -/
theorem Minimum.ancestors_bound (hm : Minimum G d w) (hd : 0 < d)
    (H : Charged G S α β d) (hv : v ∈ S)
    (low : ∀ ⦃x p⦄, Path G S x v p → 0 < α x → α x + p.length ≤ d) :
    w ≤ (ancestors G S v).card := by
  let T := ancestors G S v
  have ht : v ∈ T := self_mem_ancestors G hv
  have sub : T ⊆ S := fun _ h => (mem_ancestors.mp h).1
  have closed : Closed (flip G) S T := ancestors_closed G S v
  have keep : ∀ ⦃x y p⦄, Path G S x y p → y ∈ T → Path G T x y p := by
    intro x y p hp hy
    exact { hp with inside := fun z hz => closed.along hp.reverse hy _ (List.mem_reverse.mpr hz) }
  have reach (x) (hx : x ∈ T) : ∃ p, Path G T x v p := by
    obtain ⟨p, hp⟩ := (mem_ancestors.mp hx).2
    exact ⟨_, keep hp ht⟩
  let extra := fun x => x = v ∨ ∃ y ∈ S, y ∉ T ∧ G x y
  let b := fun x => if extra x then 2 else min 2 (β x)
  have last : b v = 2 := ite_eq_left (show extra v from .inl rfl)
  have cap (x) : b x ≤ 2 := by unfold b; split <;> omega
  apply hm (S := T) (α := α) (β := b)
  refine ⟨?_, .inr ⟨v, ht, reach, last, fun x _ => cap x,
    fun _ _ hp => low (hp.mono sub)⟩⟩
  constructor
  · intro x hx
    obtain ⟨a, p, hpos, hp⟩ := H.starts x (sub hx)
    exact ⟨a, _, hpos, keep hp hx⟩
  · intro x hx
    obtain ⟨p, hp⟩ := reach x hx
    exact ⟨v, p, by omega, hp⟩
  · exact fun _ hc => H.cycle (cycle_mono sub hc)
  · intro x y p hp hx hy
    by_cases h : extra y
    · rcases h with rfl | ⟨z, hz, hzt, e⟩
      · have := low (hp.mono sub) hx
        have := cap y
        omega
      · obtain ⟨u, q, hu, hq⟩ := H.stops z hz
        have avoid : ∀ a ∈ q, a ∉ T :=
          fun _ ha => closed.avoid hq.reverse hzt _ (List.mem_reverse.mpr ha)
        have dis : List.Disjoint p q := fun _ ha hb => avoid _ hb (hp.inside _ ha)
        have := H.test ((hp.mono sub).append hq e dis) hx hu
        rw [List.length_append] at this
        have := hq.positive
        have := cap y
        omega
    · have he : b y = min 2 (β y) := ite_eq_right h
      have := H.test (hp.mono sub) hx (by omega)
      omega
  · intro x hx
    have := H.indegree x (sub hx)
    have h : (inNeighbors G S x).card ≤ (inNeighbors G T x).card := closed.out_le hx
    omega
  · intro x hx hsmall
    have hex : ¬ extra x := fun he => hsmall.ne (ite_eq_left he)
    have he : b x = min 2 (β x) := ite_eq_right hex
    have := H.outdegree x (sub hx) (by omega)
    have hc : (outNeighbors G S x).card ≤ (outNeighbors G T x).card := by
      apply card_le_card
      intro y hy
      obtain ⟨hy, e⟩ := mem_outNeighbors.mp hy
      exact mem_outNeighbors.mpr ⟨by
        by_contra hn
        exact hex (.inr ⟨y, hy, hn, e⟩), e⟩
    omega

theorem Minimum.cover (hm : Minimum G d w) (H : Charged G S α β d)
    (hfull : Full G S β d) (hsmall : S.card < w) (hx : x ∈ S) :
    Covered G S α β d x := by
  by_contra hn
  exact hsmall.not_ge (hm ⟨H, .inl ⟨hfull, x, hx, hn⟩⟩)

theorem Minimum.large_score (hm : Minimum G d w) (hd : 0 < d)
    (H : Charged G S α β d) (hsize : S.card ≤ w) (hu : x ∈ S)
    (hz : z ∈ S) (miss : ∀ p, Path G S z x p → False) :
    ∃ a p, Path G S a x p ∧ 0 < α a ∧ d < α a + p.length := by
  by_contra hn
  have h := hm.ancestors_bound hd H hu (by
    intro a p hp ha
    by_contra h
    exact hn ⟨a, p, hp, ha, by omega⟩)
  have ss : ancestors G S x ⊂ S := by
    refine ⟨fun _ h => (mem_ancestors.mp h).1, ?_⟩
    intro hs
    obtain ⟨p, hp⟩ := (mem_ancestors.mp (hs hz)).2
    exact miss p hp
  exact (card_lt_card ss).not_ge (hsize.trans h)

/-- A regular set cannot contain a receiver whose tests are all strict. -/
theorem Covered.tight (hc : Covered G S α β d x) (ho : Oriented G) :
    ∃ y p, Path G S x y p ∧ 0 < α x ∧ 0 < β y ∧
      α x + p.length + β y = 2*d + 1 := by
  obtain ⟨T, k, hx, hs, _, _, h⟩ := hc
  obtain ⟨t, htx⟩ := (h.tour ho).some.start_at hx
  subst x
  have := h.positive
  refine ⟨_, _, t.path.mono hs, ?_, ?_, ?_⟩
  · rw [h.initial _ hx]
    omega
  · rw [h.terminal _ t.path.end_in]
    omega
  · rw [h.initial _ hx, h.terminal _ t.path.end_in, t.len, h.size]
    omega

/-- Each vertex of a small child-closed set lies in an isolated regular
part, with the original charges on the set. -/
theorem Minimum.closed (hm : Minimum G d w) (ho : Oriented G) (hd : 0 < d)
    (H : Charged G S α β d) (hsize : S.card ≤ w)
    (sub : Z ⊆ S) (small : Z.card < w) (closed : Closed G S Z)
    (hfull : ∀ x ∈ Z, d ≤ (outNeighbors G S x).card + β x)
    (hx : x ∈ Z) : Covered G S α β d x := by
  let recvs := fun y => ∃ a ∈ S, a ∉ Z ∧ G a y
  let c := fun y => if recvs y then d else α y
  have strict : ∀ ⦃y z p⦄, Path G Z y z p → recvs y → 0 < β z →
      c y + p.length + β z < 2*d + 1 := by
    intro y z p hp hy hz
    have hc : c y = d := ite_eq_left hy
    obtain ⟨u, hu, hn, e⟩ := hy
    obtain ⟨a, q, hq, ha, hlong⟩ := hm.large_score hd H hsize hu (sub hx)
      (fun _ hr => hn (closed.along hr hx _ hr.end_mem))
    have dis : List.Disjoint q p := fun _ h h' => closed.avoid hq hn _ h (hp.inside _ h')
    have := H.test (hq.append (hp.mono sub) e dis) ha hz
    rw [List.length_append] at this
    omega
  have full : Full G Z β d := by
    intro y hy
    have := hfull y hy
    have := closed.out_le hy
    omega
  have new : Charged G Z c β d := by
    constructor
    · intro y hy
      obtain ⟨a, p, ha, hp⟩ := H.starts y (sub hy)
      rcases last_entry hp hy with keep | ⟨u, hu, hn, b, q, e, hq⟩
      · exact ⟨a, p, by unfold c; split <;> omega, keep⟩
      · exact ⟨b, q, by rw [show c b = d from ite_eq_left
          (show recvs b from ⟨u, hu, hn, e⟩)]; exact hd, hq⟩
    · intro y hy
      obtain ⟨b, p, hb, hp⟩ := H.stops y (sub hy)
      exact ⟨b, p, hb, closed.keep hp hy⟩
    · exact fun _ hc => H.cycle (cycle_mono sub hc)
    · intro y z p hp hy hz
      by_cases h : recvs y
      · exact (strict hp h hz).le
      · have he : c y = α y := ite_eq_right h
        rw [he] at hy ⊢
        exact H.test (hp.mono sub) hy hz
    · intro y hy
      by_cases h : recvs y
      · rw [show c y = d from ite_eq_left h]
        omega
      · have hle : (inNeighbors G S y).card ≤ (inNeighbors G Z y).card := by
          apply card_le_card
          intro u hu
          obtain ⟨hu, e⟩ := mem_inNeighbors.mp hu
          exact mem_inNeighbors.mpr ⟨by
            by_contra hn
            exact h ⟨u, hu, hn, e⟩, e⟩
        rw [show c y = α y from ite_eq_right h]
        have := H.indegree y (sub hy)
        omega
    · exact fun y hy _ => full y hy
  have none (y) (hy : y ∈ Z) : ¬ recvs y := by
    intro h
    obtain ⟨z, p, hp, _, hz, he⟩ := (hm.cover new full small hy).tight ho
    exact (strict hp h hz).ne he
  have parents : Closed (flip G) S Z := by
    intro y hy u hu e
    by_contra hn
    exact none y hy ⟨u, hu, hn, e⟩
  obtain ⟨T, k, hxt, hsub, hc, hp, reg⟩ := hm.cover new full small hx
  refine ⟨T, k, hxt, hsub.trans sub, closed.trans hc hsub, parents.trans hp hsub,
    reg.positive, reg.size, reg.indegree, reg.outdegree, ?_, reg.terminal⟩
  intro y hy
  have he : c y = α y := ite_eq_right (none y (hsub hy))
  exact he.symm.trans (reg.initial y hy)

/-- If a minimum of the first class had a proper sink reachable from
its witness, isolation would cover the witness too. -/
theorem First.strong (hf : First G S α β d) (hm : Minimum G d S.card)
    (ho : Oriented G) (hd : 0 < d) (H : Charged G S α β d) : Strong G S := by
  obtain ⟨hfull, x, hx, hn⟩ := hf
  obtain ⟨T, ⟨y, hy⟩, hs, ht, hc, reach⟩ := exists_source_to (flip G) hx
  by_cases he : T = S
  · subst T
    intro a ha b hb
    obtain ⟨p, hp⟩ := ht b hb a ha
    exact ⟨_, hp.reverse⟩
  · have hlt : T.card < S.card := card_lt_card (ssubset_iff_of_subset hs |>.mpr (by
      by_contra h
      exact he (Subset.antisymm hs (fun a ha => by
        by_contra hu
        exact h ⟨a, ha, hu⟩))))
    have covered := hm.closed ho hd H le_rfl hs hlt
      (fun a ha b hb e => hc b hb a ha e) (fun a ha => hfull a (hs ha)) hy
    obtain ⟨U, k, hyu, hus, huc, hup, reg⟩ := covered
    obtain ⟨p, hp⟩ := reach y hy
    exact False.elim (hn ⟨U, k, hup.along hp hyu _ hp.end_mem, hus, huc, hup, reg⟩)

/-- Removing the initial vertex of a path leaves a path from one
of its children in the vertex-deleted graph. -/
theorem after_start [DecidableEq V] (hp : Path G S x y p) (hne : y ≠ x) :
    ∃ a q, G x a ∧ Path G (S.erase x) a y q := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  cases l with
  | nil => exact False.elim (hne (Option.some.inj hp.last).symm)
  | cons a r =>
    have hq : Path G S a y (a :: r) := hp.suffix (p := [x])
    refine ⟨a, a :: r, (List.isChain_cons_cons.mp hp.chain).1, { hq with inside := ?_ }⟩
    intro w hw
    exact mem_erase.mpr ⟨fun he => (List.nodup_cons.mp hp.nodup).1 (he ▸ hw), hq.inside _ hw⟩

theorem single_loss [DecidableEq V] (G : V → V → Prop) (S : Finset V) (x y : V) :
    (inNeighbors G S y).card ≤ (inNeighbors G (S.erase x) y).card + if G x y then 1 else 0 := by
  split
  · apply le_trans _ (card_insert_le x _)
    apply card_le_card
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    by_cases he : a = x
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem (mem_inNeighbors.mpr ⟨mem_erase.mpr ⟨he, ha⟩, e⟩)
  · rename_i hn
    rw [Nat.add_zero]
    apply card_le_card
    intro a ha
    obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
    exact mem_inNeighbors.mpr ⟨mem_erase.mpr ⟨fun he => hn (he ▸ e), ha⟩, e⟩

/-- Deleting any one vertex from a counterexample gives a candidate. -/
theorem initial_candidate (ho : Oriented G) (hs : Strong G S) (hne : S.Nonempty)
    (hd : 0 < d) (hi : ∀ x ∈ S, d ≤ (inNeighbors G S x).card)
    (hout : ∀ x ∈ S, d ≤ (outNeighbors G S x).card)
    (hc : ∀ ⦃p⦄, Cycle G S p → p.length ≤ 2*d) :
    ∃ T α β, Candidate G T α β d := by
  classical
  obtain ⟨v, hv⟩ := hne
  let T := S.erase v
  let a := fun x => if G v x then 1 else 0
  let b := fun x => if G x v then 1 else 0
  have sub : T ⊆ S := erase_subset _ _
  have full : Full G T b d :=
    fun x hx => (hout x (sub hx)).trans (single_loss (flip G) S v x)
  obtain ⟨z, hz⟩ := card_pos.mp (hd.trans_le (hout v hv))
  obtain ⟨hz, e⟩ := mem_outNeighbors.mp hz
  have hzt : z ∈ T := mem_erase.mpr ⟨fun h => ho e (h ▸ e), hz⟩
  refine ⟨T, a, b, ?_, .inl ⟨full, z, hzt, ?_⟩⟩
  · constructor
    · intro x hx
      obtain ⟨p, hp⟩ := hs v hv x (sub hx)
      obtain ⟨y, q, hy, hq⟩ := after_start hp (mem_erase.mp hx).1
      exact ⟨y, q, by simp [a, hy], hq⟩
    · intro x hx
      obtain ⟨p, hp⟩ := hs x (sub hx) v hv
      obtain ⟨y, q, hy, hq⟩ := after_start hp.reverse (mem_erase.mp hx).1
      change G y v at hy
      exact ⟨y, _, by simp [b, hy], hq.reverse⟩
    · exact fun _ h => hc (cycle_mono sub h)
    · intro x y p hp hx hy
      have ex : G v x := by by_contra hn; simp [a, hn] at hx
      have ey : G y v := by by_contra hn; simp [b, hn] at hy
      have hn : v ∉ p := fun h => notMem_erase _ _ (hp.inside v h)
      have := hc ⟨_, _, (hp.mono sub).cons hv ex hn, ey⟩
      simp only [List.length_cons] at this
      simp only [a, b, ite_eq_left ex, ite_eq_left ey]
      omega
    · exact fun x hx => (hi x (sub hx)).trans (single_loss G S v x)
    · exact fun x hx _ => full x hx
  · rintro ⟨U, k, hzu, _, _, _, reg⟩
    have hz' := reg.terminal z hzu
    have := reg.positive
    simp [b, ho e] at hz'
    omega

theorem Second.strong (B : Second G S α β d v) (hm : Minimum G d S.card)
    (hd : 0 < d) (H : Charged G S α β d) : Strong G S := by
  obtain ⟨T, ⟨a, ha⟩, sub, strong, closed⟩ := exists_source (flip G)
    (show S.Nonempty from ⟨v, B.root⟩)
  have hc : Closed G S T := fun x hx y hy e => closed y hy x hx e
  obtain ⟨p, hp⟩ := B.reach a (sub ha)
  have hv := hc.along hp ha v hp.end_mem
  have hall : S ⊆ T := by
    intro x hx
    by_contra hn
    obtain ⟨q, hq⟩ := B.reach x hx
    rcases last_entry hq hv with keep | ⟨u, hu, hut, y, r, e, hr⟩
    · exact hn keep.start_in
    obtain ⟨z, l, hl, hz, hbig⟩ := hm.large_score hd H le_rfl hu B.root
      (fun _ h => hut (hc.along h hv _ h.end_mem))
    have dis : List.Disjoint l r := fun _ h h' => hc.avoid hl hut _ h (hr.inside _ h')
    have := B.bound (hl.append (hr.mono sub) e dis) hz
    rw [List.length_append] at this
    omega
  intro x hx y hy
  obtain ⟨p, hp⟩ := strong y (hall hy) x (hall hx)
  exact ⟨_, hp.reverse.mono sub⟩

end Jackson.Circle
