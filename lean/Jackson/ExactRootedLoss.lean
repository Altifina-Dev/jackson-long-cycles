import Jackson.ExactRootedReturn

/-!
# The cost of deletion, §5.3

For the initial path W we count the position of a lost parent itself.
On the second path P, two arbitrary parents in their original order
give the comparisons in the paragraph following (20). The first and
last loss specialize these estimates to the entire interval of losses.
-/

namespace Jackson.Rooted
open Finset

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S H B J : Finset V}
    {r x y z e a b t q w v : V} {D n C δ : ℕ} {P R A W L : List V}

/-- Equation (19), with A the portion of W strictly before the chosen
sender a. This works at the last sender and at every earlier one. -/
theorem Least.position19 (h : Least G S B r x y z e D n C)
    (hp : Path G B e w W) (split : W = A ++ a :: L) (ed : G a v)
    (send : Sends G S B r x q) (hv : v ∈ leftOver G B W q) :
    A.length + 1 + orderTo G (leftOver G B W q) v q + 3 ≤ (inNeighbors G S e).card := by
  obtain ⟨p,hp',he,_⟩ := order_spec (left_reach hv)
  subst W
  have off : List.Disjoint (A ++ [a]) p := by
    intro i hi hm
    apply (mem_sdiff.mp (left_sub (hp'.inside i hm))).2
    apply List.mem_toFinset.mpr
    rw [show A ++ a :: L = (A ++ [a]) ++ L by simp]
    exact List.mem_append_left _ hi
  have sub : leftOver G B (A ++ a :: L) q ⊆ B := left_sub.trans sdiff_subset
  obtain ⟨m,hm,hl⟩ := h.toBlock.return_path (hp.through.append (hp'.mono sub) ed off) send
  have := h.cap hm
  rw [List.length_append,List.length_append,List.length_singleton] at hl
  omega

/-- The last lost parent is at position A.length + 1. Any earlier
lost parent is at position L.length + 1. Equality is allowed. -/
def PositionBounds (G : V → V → Prop) (H : Finset V) (t q : V) (P : List V) : Prop :=
  ∀ v R, Path G (H \ P.toFinset) v q R →
    ∀ A b B, P = A ++ b :: B → G b v →
      A.length + 1 + R.length ≤ orderTo G H t q ∧
        ∀ L a U, P = L ++ a :: U → G a v → L.length ≤ A.length →
          A.length - L.length + R.length ≤ orderTo G H v q

theorem PositionBounds.cons (pos : PositionBounds G (H.erase t) w q P)
    (ht : t ∈ H) (edge : G t w) (reach : ∃ l, Path G (H.erase t) w q l)
    (best : ∀ u, G t u → (∃ l, Path G (H.erase t) u q l) →
      orderTo G (H.erase t) w q ≤ orderTo G (H.erase t) u q) :
    PositionBounds G H t q (t :: P) := by
  intro v R hr A b B eq ed
  have eqset : H \ (t :: P).toFinset = H.erase t \ P.toFinset := by
    ext a
    simp only [mem_sdiff,List.toFinset_cons,mem_insert,mem_erase,not_or]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  rw [eqset] at hr
  have er : ∃ l, Path G (H.erase t) v q l := ⟨_,hr.mono sdiff_subset⟩
  have mono := order_mono (erase_subset t H) er
  have len := order_bound (hr.mono (sdiff_subset.trans (erase_subset t H)))
  cases A with
  | nil =>
    have etv : G t v := (List.cons.inj eq).1.symm ▸ ed
    have h₁ := step_bound ht etv er
    have h₂ := order_bound (hr.mono (show H.erase t \ P.toFinset ⊆ H.erase t from sdiff_subset))
    constructor
    · simp only [List.length_nil]; omega
    · intro L a U _ _ _
      simp only [List.length_nil, Nat.zero_sub, zero_add]
      exact len
  | cons u A =>
    obtain ⟨h₁,h₂⟩ := pos _ _ hr A b B (List.cons.inj eq).2 ed
    have gain := step_bound ht edge reach
    constructor
    · rw [List.length_cons]; omega
    · intro L a U first send le
      cases L with
      | nil =>
        have near := best v ((List.cons.inj first).1.symm ▸ send) er
        rw [List.length_cons,List.length_nil]
        omega
      | cons j L =>
        rw [List.length_cons,List.length_cons] at le ⊢
        have := h₂ L a U (List.cons.inj first).2 send (by omega)
        omega

/-- The deletion rule supplies the count estimates used by the integral
proof together with the separate positional comparisons of §5.3. -/
theorem greedy_with_positions (hne : ∃ p, Path G H t q p) :
    ∃ P, Greedy G H t q P ∧ PositionBounds G H t q P := by
  classical
  induction hsize : H.card using Nat.strong_induction_on generalizing H t with
  | h n ih =>
  obtain ⟨p, hp⟩ := hne
  by_cases he : t = q
  · subst t
    refine ⟨[],⟨Path.singleton hp.start_in,?_,?_⟩,by simp [PositionBounds]⟩
    · simp [inNeighbors, outNeighbors]
    simp [inNeighbors, outNeighbors]
  by_cases e : G t q
  · have hne : q ∉ [t] := by simp [Ne.symm he]
    have path := (Path.singleton hp.start_in).snoc hp.end_in e hne
    have bound : ∀ v, (inNeighbors G [t].toFinset v).card ≤ 1 := by
      intro v
      have sub : inNeighbors G [t].toFinset v ⊆ [t].toFinset :=
        fun _ h => (mem_inNeighbors.mp h).1
      simpa using Finset.card_le_card sub
    have base : Greedy G H t q [t] := by
      refine ⟨path,bound q,?_⟩
      intro v hv R hR hpos
      have ev : G t v := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        obtain ⟨ha, e⟩ := mem_inNeighbors.mp ha
        have hat : a = t := by simpa using ha
        exact hat ▸ e
      have hno : t ∉ R := fun hm => (Finset.mem_sdiff.mp (hR.inside t hm)).2 (by simp)
      have hR' := hR.mono (show H \ [t].toFinset ⊆ H from Finset.sdiff_subset)
      have h1 := order_bound (hR'.cons hp.start_in ev hno)
      have h2 := order_bound hR'
      have := bound v
      rw [List.length_cons] at h1
      omega
    refine ⟨[t],base,?_⟩
    intro v R hr A b B eq edge
    have le := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at le
    have zero : A = [] := List.length_eq_zero_iff.mp (by omega)
    subst A
    have heq : t = b := (List.cons.inj eq).1
    have hv : G t v := heq.symm ▸ edge
    have off : t ∉ R := fun hm => (mem_sdiff.mp (hr.inside t hm)).2 (by simp)
    have hR := hr.mono (show H \ [t].toFinset ⊆ H from sdiff_subset)
    have one := order_bound (hR.cons hp.start_in hv off)
    rw [List.length_cons] at one
    exact ⟨by simp; omega,fun _ _ _ _ _ _ => by have := order_bound hR; simp; omega⟩
  let U := (H.erase t).filter (fun w => G t w ∧ ∃ p, Path G (H.erase t) w q p)
  have hu : U.Nonempty := by
    obtain ⟨v, l, _, hl, etv, hno⟩ := hp.uncons he
    have hl' : Path G (H.erase t) v q l :=
      { hl with inside := fun w hw =>
          Finset.mem_erase.mpr ⟨fun e => hno (e ▸ hw), hl.inside w hw⟩ }
    exact ⟨v, Finset.mem_filter.mpr ⟨hl'.start_in, etv, l, hl'⟩⟩
  obtain ⟨w, hw, hmin⟩ := U.exists_min_image (fun w => orderTo G (H.erase t) w q) hu
  obtain ⟨_, etw, hwq⟩ := Finset.mem_filter.mp hw
  have hlt : (H.erase t).card < n := hsize ▸ Finset.card_erase_lt_of_mem hp.start_in
  obtain ⟨P,g,pos⟩ := ih _ hlt hwq rfl
  have best : ∀ v, G t v → (∃ p, Path G (H.erase t) v q p) →
      orderTo G (H.erase t) w q ≤ orderTo G (H.erase t) v q := by
    rintro v etv ⟨l,hl⟩
    exact hmin v (Finset.mem_filter.mpr ⟨hl.start_in,etv,l,hl⟩)
  exact ⟨_,g.cons hp.start_in etw e best,pos.cons hp.start_in etw hwq best⟩

/-- Equation (20) for every surviving source J and continuation w to q.
The length of L is f, the number of edges on that continuation. -/
theorem Allowed.source20 (allow : Allowed G H r x y q D)
    (greedy : Greedy G H t q P) (hl : 60 < D) (hδ : δ ≤ 1)
    (start : orderTo G H t q + 3 ≤ D)
    (child : δ = 0 → ∀ u ∈ H, G r u → orderTo G H u q + 3 ≤ D)
    (sub : J ⊆ Rooted.remaining G H P q) (strong : Strong G J)
    (closed : ∀ a ∈ Rooted.remaining G H P q, ∀ b ∈ J, G a b → a ∈ J)
    (hw : w ∈ J) (hp : Path G (H \ P.toFinset) w q (w :: L))
    (miss : ∀ i ∈ L, i ∉ J) (hqx : q ≠ x) (hv : v ∈ J) :
    min (D - allowance G r v δ) (orderTo G J v w + L.length + 2) ≤
      (inNeighbors G J v).card + (inNeighbors G {q,y,x} v).card := by
  obtain ⟨p,hp',he,_⟩ := order_spec (strong v hv w hw)
  have hj := sub.trans remaining_sub
  have hd : List.Disjoint p L := fun i hi hm => miss i hm (hp'.inside i hi)
  have floor := allow.remaining greedy hl hδ start child (hj hv)
    ((hp'.mono hj).continueTo hp hd)
  rw [List.length_append,he] at floor
  have hqy : q ≠ y := fun eq => allow.outside (eq ▸ allow.target)
  have count := remaining_count sub closed hv hqy hqx
  omega

/-- First and last losses. M is the interval from the first lost parent
through the last, inclusive. For one lost parent its order is one. -/
theorem PositionBounds.first_last (pos : PositionBounds G H t q P)
    (hr : Path G (H \ P.toFinset) v q R) {M U : List V}
    (split : P = L ++ M ++ U) (first : M.head? = some a) (last : M.getLast? = some b)
    (ea : G a v) (eb : G b v) (before : ∀ u ∈ L, ¬ G u v) (after : ∀ u ∈ U, ¬ G u v) :
    L.length + M.length + R.length ≤ orderTo G H t q ∧
    M.length - 1 + R.length ≤ orderTo G H v q ∧
    (inNeighbors G P.toFinset v).card ≤ M.length := by
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨m,hm⟩ := List.head?_eq_some_iff.mp first
  have le : P = (L ++ l) ++ b :: U := by rw [split,hl]; simp
  have fe : P = L ++ a :: (m ++ U) := by rw [split,hm]; simp
  obtain ⟨h₁,h₂⟩ := pos _ _ hr _ _ _ le eb
  have len := h₂ L a _ fe ea (by rw [List.length_append]; omega)
  rw [List.length_append] at h₁ len
  have ml : M.length = l.length + 1 := by rw [hl,List.length_append,List.length_singleton]
  refine ⟨by omega,by omega,?_⟩
  have sub : inNeighbors G P.toFinset v ⊆ M.toFinset := by
    intro w hw
    obtain ⟨hw,ed⟩ := mem_inNeighbors.mp hw
    rw [split] at hw
    have mem := (List.mem_append.mp (List.mem_toFinset.mp hw)).resolve_right
      (fun h => after w h ed)
    exact List.mem_toFinset.mpr ((List.mem_append.mp mem).resolve_left (fun h => before w h ed))
  exact (card_le_card sub).trans (List.toFinset_card_le _)

end Jackson.Rooted
