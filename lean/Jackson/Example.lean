import Jackson.Statement
import Jackson.RootedLocate
import Jackson.Regular
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange

/-!
# Sharpness and the cycle partition comparison in §1

A vertex is either the common vertex (position zero) or a pair consisting
of a copy number and one of its other positions. All the copies use the
same orientation. The number of copies and the degree are independent.
-/

namespace Jackson
open Finset

/-- The arithmetic implication of the partition result cited in §1.
A cover by cycles suffices. The existence and size of the cover are hypotheses. -/
theorem longCycle_of_cycle_cover {V : Type*} {G : V → V → Prop} {S : Finset V}
    {d : ℕ} (hne : S.Nonempty) (P : Finset (List V))
    (cycles : ∀ p ∈ P, Cycle G S p) (cover : ∀ x ∈ S, ∃ p ∈ P, x ∈ p)
    (bound : P.card ≤ S.card / (2*d+1)) : LongCycle G S d := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, hp, _⟩ := cover x hx
  have sub : S ⊆ P.biUnion List.toFinset := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := cover y hy
    exact mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr hyq⟩
  by_contra hn
  have lt : (∑ q ∈ P, q.toFinset.card) < ∑ _q ∈ P, (2*d+1) := by
    apply sum_lt_sum_of_nonempty ⟨p, hp⟩
    intro q hq
    have hc := cycles q hq
    obtain ⟨_, _, hpath, _⟩ := hc
    rw [List.toFinset_card_of_nodup hpath.nodup]
    exact lt_of_not_ge (fun h => hn ⟨q, cycles q hq, h⟩)
  rw [sum_const_nat (fun _ _ => rfl)] at lt
  exact (not_lt_of_ge ((Nat.le_div_iff_mul_le (by omega)).mp bound))
    (lt_of_le_of_lt ((card_le_card sub).trans card_biUnion_le) lt)

namespace Sharpness

abbrev Vertex (d m : ℕ) := Option (Fin m × Fin (2*d))

variable {d m : ℕ} {i j : Fin m} {x y : Vertex d m}

/-- The vertex set of a single copy contains the common vertex. -/
def copy (d : ℕ) (i : Fin m) : Finset (Vertex d m) :=
  insert none (univ.image (fun k : Fin (2*d) => some (i,k)))

@[simp] theorem hub_mem (i : Fin m) : (none : Vertex d m) ∈ copy d i := by
  simp [copy]

@[simp] theorem mem_copy {k : Fin (2*d)} : some (j,k) ∈ copy d i ↔ i = j := by
  simp [copy]

theorem copy_order (d : ℕ) (i : Fin m) : (copy d i).card = 2*d+1 := by
  have inj : Function.Injective (fun k : Fin (2*d) => some (i,k)) := by
    intro a b h
    simpa using h
  rw [copy, card_insert_of_notMem (by simp), card_image_of_injective _ inj]
  simp

theorem order (d m : ℕ) : (univ : Finset (Vertex d m)).card = 2*m*d+1 := by
  simp [Vertex, Nat.mul_assoc, Nat.mul_left_comm]

/-- Positions in one copy run from zero through twice the degree. -/
def slot : Vertex d m → ℕ
  | none => 0
  | some (_,k) => k.val + 1

theorem slot_le (x : Vertex d m) : slot x ≤ 2*d := by
  rcases x with _ | ⟨i,k⟩
  · exact Nat.zero_le _
  · exact k.isLt

theorem slot_injective (hx : x ∈ copy d i) (hy : y ∈ copy d i)
    (h : slot x = slot y) : x = y := by
  rcases x with _ | ⟨j,k⟩ <;> rcases y with _ | ⟨l,r⟩ <;> simp [slot] at *
  exact ⟨hx.symm.trans hy, Fin.ext h⟩

/-- The two alternatives give forward steps of one to d positions,
respectively without and with a wrap through position zero. -/
def arc (d m : ℕ) (x y : Vertex d m) : Prop :=
  (∃ i : Fin m, x ∈ copy d i ∧ y ∈ copy d i) ∧
  ((slot x < slot y ∧ slot y ≤ slot x + d) ∨ slot y + d < slot x)

theorem oriented (d m : ℕ) : Oriented (arc d m) := by
  rintro a b ⟨_, e⟩ ⟨_, e'⟩
  omega

theorem tournament (hx : x ∈ copy d i) (hy : y ∈ copy d i) (hne : x ≠ y) :
    arc d m x y ∨ arc d m y x := by
  have neq : slot x ≠ slot y := fun h => hne (slot_injective hx hy h)
  by_cases h : (slot x < slot y ∧ slot y ≤ slot x + d) ∨ slot y + d < slot x
  · exact .inl ⟨⟨i,hx,hy⟩,h⟩
  exact .inr ⟨⟨i,hy,hx⟩,by omega⟩

private def atSlot (d : ℕ) (i : Fin m) (t : ℕ) : Vertex d m :=
  if h : 0 < t ∧ t ≤ 2*d then some (i, ⟨t-1, by omega⟩) else none

private theorem atSlot_mem (d : ℕ) (i : Fin m) (t : ℕ) : atSlot d i t ∈ copy d i := by
  unfold atSlot
  split <;> simp

private theorem slot_atSlot {t : ℕ} (i : Fin m) (ht : t ≤ 2*d) :
    slot (atSlot d i t) = t := by
  unfold atSlot
  split <;> simp only [slot] <;> omega

/-- Take the (k+1)-st successor, including the wrap at the end of the circle. -/
private def jump (x : Vertex d m) (k : Fin (2*d)) : ℕ :=
  if slot x + k.val < 2*d then slot x + k.val + 1 else slot x + k.val - 2*d

private def nextAt (i : Fin m) (x : Vertex d m) (k : Fin (2*d)) :=
  atSlot d i (jump x k)

private theorem nextAt_slot (i : Fin m) (x : Vertex d m) (k : Fin (2*d)) :
    slot (nextAt i x k) = jump x k := by
  apply slot_atSlot
  have := slot_le x
  unfold jump
  split <;> omega

private theorem nextAt_inj (i : Fin m) (x : Vertex d m) :
    Function.Injective (nextAt i x) := by
  intro a b h
  have e := congrArg slot h
  rw [nextAt_slot, nextAt_slot] at e
  apply Fin.ext
  unfold jump at e
  split at e <;> split at e <;> omega

private def low (k : Fin d) : Fin (2*d) := ⟨k.val, by omega⟩
private def high (k : Fin d) : Fin (2*d) := ⟨d + k.val, by omega⟩

private theorem low_inj : Function.Injective (@low d) := by
  intro a b h
  exact Fin.ext (congrArg (fun k : Fin (2*d) => k.val) h)

private theorem high_inj : Function.Injective (@high d) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem degrees_of_lower {V : Type*} {G : V → V → Prop} {S : Finset V}
    {a : V} {n : ℕ} (ho : Oriented G) (ha : a ∈ S) (size : S.card = 2*n+1)
    (hin : n ≤ (inNeighbors G S a).card) (hout : n ≤ (outNeighbors G S a).card) :
    (inNeighbors G S a).card = n ∧ (outNeighbors G S a).card = n := by
  have := Circle.degree_bound ho ha
  omega

/-- Every vertex has exactly d parents and d children inside its own copy. -/
theorem regular (hx : x ∈ copy d i) :
    (inNeighbors (arc d m) (copy d i) x).card = d ∧
    (outNeighbors (arc d m) (copy d i) x).card = d := by
  apply degrees_of_lower (oriented d m) hx (copy_order d i)
  · have le : (univ : Finset (Fin d)).card ≤ (inNeighbors (arc d m) (copy d i) x).card := by
      apply card_le_card_of_injOn (nextAt i x ∘ high) _ ((nextAt_inj i x).comp high_inj).injOn
      intro k _
      have hm : nextAt i x (high k) ∈ copy d i := atSlot_mem _ _ _
      exact mem_inNeighbors.mpr ⟨hm, ⟨i, hm, hx⟩, by
        simp only [Function.comp_apply, nextAt_slot, jump, high]
        split <;> omega⟩
    simpa using le
  · have le : (univ : Finset (Fin d)).card ≤ (outNeighbors (arc d m) (copy d i) x).card := by
      apply card_le_card_of_injOn (nextAt i x ∘ low) _ ((nextAt_inj i x).comp low_inj).injOn
      intro k _
      have hm : nextAt i x (low k) ∈ copy d i := atSlot_mem _ _ _
      exact mem_outNeighbors.mpr ⟨hm, ⟨i, hx, hm⟩, by
        simp only [Function.comp_apply, nextAt_slot, jump, low]
        split <;> omega⟩
    simpa using le

private theorem pair_inj (f : Fin d → Fin (2*d)) (hf : Function.Injective f) :
    Function.Injective (fun t : Fin m × Fin d => some (t.1, f t.2)) := by
  rintro ⟨a,k⟩ ⟨b,l⟩ h
  simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, hf h.2⟩

/-- Only the common vertex gains neighbors from other copies. -/
theorem hub_degrees (d m : ℕ) :
    (inNeighbors (arc d m) univ none).card = m*d ∧
    (outNeighbors (arc d m) univ none).card = m*d := by
  apply degrees_of_lower (oriented d m) (mem_univ _) (by rw [order, Nat.mul_assoc])
  · have le : (univ : Finset (Fin m × Fin d)).card ≤ (inNeighbors (arc d m) univ none).card := by
      apply card_le_card_of_injOn _ _ (pair_inj high high_inj).injOn
      rintro ⟨a,k⟩ _
      exact mem_inNeighbors.mpr ⟨mem_univ _, ⟨a, by simp, by simp⟩, by
        simp only [slot, high]
        omega⟩
    simpa using le
  · have le : (univ : Finset (Fin m × Fin d)).card ≤ (outNeighbors (arc d m) univ none).card := by
      apply card_le_card_of_injOn _ _ (pair_inj low low_inj).injOn
      rintro ⟨a,k⟩ _
      exact mem_outNeighbors.mpr ⟨mem_univ _, ⟨a, by simp, by simp⟩, by
        simp only [slot, low]
        omega⟩
    simpa using le

theorem other_degrees (i : Fin m) (k : Fin (2*d)) :
    (inNeighbors (arc d m) univ (some (i,k))).card = d ∧
    (outNeighbors (arc d m) univ (some (i,k))).card = d := by
  have hin : inNeighbors (arc d m) univ (some (i,k)) =
      inNeighbors (arc d m) (copy d i) (some (i,k)) := by
    ext z
    simp only [mem_inNeighbors, mem_univ, true_and, iff_and_self]
    rintro ⟨⟨a, hz, ha⟩, _⟩
    rwa [← mem_copy.mp ha]
  have hout : outNeighbors (arc d m) univ (some (i,k)) =
      outNeighbors (arc d m) (copy d i) (some (i,k)) := by
    ext z
    simp only [mem_outNeighbors, mem_univ, true_and, iff_and_self]
    rintro ⟨⟨a, ha, hz⟩, _⟩
    rwa [← mem_copy.mp ha]
  rw [hin, hout]
  exact regular (by simp)

/-- The nonzero positions of copy i in cyclic order. -/
def arm (d : ℕ) (i : Fin m) : List (Vertex d m) :=
  List.ofFn (fun k : Fin (2*d) => some (i,k))

@[simp] theorem arm_length (d : ℕ) (i : Fin m) : (arm d i).length = 2*d := by
  simp [arm]

@[simp] theorem hub_not_mem (d : ℕ) (i : Fin m) : none ∉ arm d i := by
  simp [arm, List.mem_ofFn]

@[simp] theorem mem_arm {k : Fin (2*d)} : some (j,k) ∈ arm d i ↔ i = j := by
  simp [arm, List.mem_ofFn]

theorem cycle_support (i : Fin m) (x : Vertex d m) :
    x ∈ none :: arm d i ↔ x ∈ copy d i := by
  rcases x with _ | ⟨j,k⟩ <;> simp

private theorem arm_path (hd : 0 < d) (i : Fin m) :
    ∃ a b, Path (arc d m) (copy d i) a b (arm d i) ∧ arc d m none a ∧ arc d m b none := by
  let a : Vertex d m := some (i, ⟨0, by omega⟩)
  let b : Vertex d m := some (i, ⟨2*d-1, by omega⟩)
  refine ⟨a, b, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨⟨i, by simp, by simp [a]⟩, ?_⟩,
    ⟨⟨i, by simp [b], by simp⟩, ?_⟩⟩
  · apply List.nodup_ofFn.mpr
    intro k l h
    simpa using h
  · rw [List.isChain_iff_getElem]
    intro k hk
    simp only [arm, List.getElem_ofFn]
    exact ⟨⟨i, by simp, by simp⟩, by simp only [slot]; omega⟩
  · exact fun v hv => (cycle_support i v).mp (.tail _ hv)
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [arm_length]; omega)]
    simp only [arm, List.getElem_ofFn, a]
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [arm_length]; omega)]
    simp only [arm, List.getElem_ofFn, List.length_ofFn, b]
  · simp only [slot, a]
    omega
  · simp only [slot, b]
    omega

theorem copy_cycle (hd : 0 < d) (i : Fin m) :
    Cycle (arc d m) (copy d i) (none :: arm d i) := by
  obtain ⟨a,b,hp,ha,hb⟩ := arm_path hd i
  exact ⟨none, b, hp.cons (hub_mem i) ha (hub_not_mem _ _), hb⟩

theorem copy_strong (hd : 0 < d) (i : Fin m) : Strong (arc d m) (copy d i) := by
  intro u hu v hv
  obtain ⟨b,l,hl,_,hmem⟩ := (copy_cycle hd i).spanAt ((cycle_support i u).mpr hu)
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ((hmem v).mp ((cycle_support i v).mpr hv))
  exact ⟨_, hl.through⟩

theorem copy_host (hd : 0 < d) (i : Fin m) : Host (arc d m) (copy d i) d :=
  ⟨oriented d m, ⟨none, hub_mem i⟩, copy_strong hd i,
    fun _ hx => (regular hx).1.ge, fun _ hx => (regular hx).2.ge⟩

private theorem some_copy (hm : 0 < m) (x : Vertex d m) : ∃ i : Fin m, x ∈ copy d i := by
  rcases x with _ | ⟨j,k⟩
  · exact ⟨⟨0,hm⟩, by simp⟩
  exact ⟨j, by simp⟩

theorem strong (hd : 0 < d) (hm : 0 < m) : Strong (arc d m) univ := by
  intro u _ v _
  obtain ⟨i, hui⟩ := some_copy hm u
  obtain ⟨j, hvj⟩ := some_copy hm v
  obtain ⟨p,hp⟩ := copy_strong hd i u hui none (hub_mem i)
  obtain ⟨q,hq⟩ := copy_strong hd j none (hub_mem j) v hvj
  exact (hp.mono (subset_univ _)).reach_append (hq.mono (subset_univ _))

theorem host (hd : 0 < d) (hm : 0 < m) : Host (arc d m) univ d := by
  have bound : ∀ u, d ≤ (inNeighbors (arc d m) univ u).card ∧
      d ≤ (outNeighbors (arc d m) univ u).card := by
    rintro (_ | ⟨i,k⟩)
    · rw [(hub_degrees d m).1, (hub_degrees d m).2]
      exact ⟨Nat.le_mul_of_pos_left d hm, Nat.le_mul_of_pos_left d hm⟩
    exact ⟨(other_degrees i k).1.ge, (other_degrees i k).2.ge⟩
  exact ⟨oriented d m, ⟨none,mem_univ _⟩, strong hd hm, fun u _ => (bound u).1,
    fun u _ => (bound u).2⟩

/-- All vertices of a path avoiding the common vertex have the same copy number. -/
private theorem path_in_copy {p : List (Vertex d m)} (hp : Path (arc d m) univ x y p)
    (avoid : none ∉ p) : ∃ i : Fin m, ∀ v ∈ p, v ∈ copy d i := by
  have hr : Path (arc d m) (univ.erase none) x y p :=
    { hp with inside := fun v hv => mem_erase.mpr ⟨by rintro rfl; exact avoid hv, mem_univ _⟩ }
  rcases x with _ | ⟨i,k⟩
  · exact (avoid hp.start_mem).elim
  refine ⟨i, hr.propagate (fun v => v ∈ copy d i) (by simp) ?_⟩
  rintro (_ | ⟨j,l⟩) hu v _ ⟨⟨a,ha,hv⟩,_⟩ _ hi
  · exact ((mem_erase.mp hu).1 rfl).elim
  rw [(mem_copy.mp hi).trans (mem_copy.mp ha).symm]
  exact hv

/-- Open a cycle at the common vertex if present. Its remaining vertices
are on one path avoiding the common vertex. -/
theorem cycle_in_copy {p : List (Vertex d m)} (hc : Cycle (arc d m) univ p) :
    ∃ i : Fin m, Cycle (arc d m) (copy d i) p := by
  by_cases h : none ∈ p
  · obtain ⟨v,q,hq,_,hsame⟩ := hc.spanAt h
    by_cases he : none = v
    · subst v
      obtain ⟨u,w,hp,e⟩ := hc
      obtain ⟨i,_,_⟩ := e.1
      refine ⟨i, Cycle.restrict ⟨u,w,hp,e⟩ ?_⟩
      intro z hz
      have := (hsame z).mp hz
      rw [hq.same_ends, List.mem_singleton] at this
      exact this.symm ▸ hub_mem i
    obtain ⟨a,r,rfl,hr,_,havoid⟩ := hq.uncons he
    obtain ⟨i,hi⟩ := path_in_copy hr havoid
    refine ⟨i, hc.restrict ?_⟩
    intro z hz
    rcases List.mem_cons.mp ((hsame z).mp hz) with rfl | hm
    · exact hub_mem i
    exact hi z hm
  obtain ⟨u,v,hp,e⟩ := hc
  obtain ⟨i,hi⟩ := path_in_copy hp h
  exact ⟨i, Cycle.restrict ⟨u,v,hp,e⟩ hi⟩

theorem cycle_bound {p : List (Vertex d m)} (hc : Cycle (arc d m) univ p) :
    p.length ≤ 2*d+1 := by
  obtain ⟨i,_,_,hp,_⟩ := cycle_in_copy hc
  exact hp.card_bound.trans_eq (copy_order d i)

theorem cycle_attained (hd : 0 < d) (hm : 0 < m) :
    ∃ p, Cycle (arc d m) univ p ∧ p.length = 2*d+1 := by
  let i : Fin m := ⟨0,hm⟩
  obtain ⟨u,v,hp,e⟩ := copy_cycle hd i
  exact ⟨_, ⟨u,v,hp.mono (subset_univ _),e⟩, by simp⟩

/-- With two distinct copies, one path visits every vertex of their union. -/
theorem path_through_two (hd : 0 < d) (hne : i ≠ j) :
    ∃ a b p, Path (arc d m) univ a b p ∧ p.length = 4*d+1 ∧
      ∀ v, v ∈ p ↔ v ∈ copy d i ∪ copy d j := by
  obtain ⟨a,b,hp,_,eb⟩ := arm_path hd i
  obtain ⟨c,e,hq,ec,_⟩ := arm_path hd j
  have left := (hp.mono (subset_univ _)).snoc (mem_univ _) eb (hub_not_mem d i)
  have dis : List.Disjoint (arm d i ++ [none]) (arm d j) := by
    rintro (_ | ⟨k,l⟩) ha hb
    · exact hub_not_mem _ _ hb
    simp at ha hb
    exact hne (ha.trans hb.symm)
  refine ⟨a,e,_,left.append (hq.mono (subset_univ _)) ec dis,?_,?_⟩
  · simp only [List.length_append, List.length_singleton, arm_length]
    omega
  rintro (_ | ⟨k,l⟩) <;> simp

theorem long_path (hd : 0 < d) (hm : 2 ≤ m) :
    ∃ a b p, Path (arc d m) univ a b p ∧ p.length = 4*d+1 := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  obtain ⟨a,b,p,hp,hl,_⟩ := path_through_two hd (show i ≠ j by simp [i,j])
  exact ⟨a,b,p,hp,hl⟩

/-- Sharpness for every positive degree and every positive number of copies. -/
theorem sharp (hd : 0 < d) (hm : 0 < m) :
    Host (arc d m) univ d ∧ (univ : Finset (Vertex d m)).card = 2*m*d+1 ∧
    (∃ p, Cycle (arc d m) univ p ∧ p.length = 2*d+1) ∧
    (∀ p, Cycle (arc d m) univ p → p.length ≤ 2*d+1) :=
  ⟨host hd hm, order d m, cycle_attained hd hm, fun _ hc => cycle_bound hc⟩

/-- With one copy, the entire host is a regular tournament. -/
theorem regular_tournament (hd : 0 < d) :
    Host (arc d 1) univ d ∧ (univ : Finset (Vertex d 1)).card = 2*d+1 ∧
    (∀ x y, x ≠ y → arc d 1 x y ∨ arc d 1 y x) ∧
    (∀ x, (inNeighbors (arc d 1) univ x).card = d ∧
      (outNeighbors (arc d 1) univ x).card = d) ∧
    (∃ p, Cycle (arc d 1) univ p ∧ p.length = 2*d+1) := by
  have full : copy d (0 : Fin 1) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [copy_order, order, Nat.mul_one]
  have mem : ∀ x, x ∈ copy d (0 : Fin 1) := fun x => full.symm ▸ mem_univ x
  refine ⟨host hd (by decide), by rw [order, Nat.mul_one],
    fun x y => tournament (mem x) (mem y), ?_, cycle_attained hd (by decide)⟩
  intro x
  simpa only [full] using regular (mem x)

/-- Even when the ratio of order to degree must exceed an arbitrary
given integer, both degree minima and the cycle bound can be attained. -/
theorem sharp_unbounded (hd : 0 < d) (r : ℕ) :
    ∃ m : ℕ, Host (arc d m) univ d ∧ r*d < (univ : Finset (Vertex d m)).card ∧
      (∃ x, (inNeighbors (arc d m) univ x).card = d ∧
        (outNeighbors (arc d m) univ x).card = d) ∧
      (∃ p, Cycle (arc d m) univ p ∧ p.length = 2*d+1) ∧
      ∀ p, Cycle (arc d m) univ p → p.length ≤ 2*d+1 := by
  obtain ⟨h,hs,existsCycle,hb⟩ := sharp hd (Nat.succ_pos r)
  refine ⟨r+1,h,?_,⟨_,other_degrees (⟨0, Nat.succ_pos r⟩ : Fin (r+1))
    (⟨0, by omega⟩ : Fin (2*d))⟩,existsCycle,hb⟩
  rw [hs, Nat.mul_assoc, Nat.succ_mul r d]
  omega

end Sharpness
end Jackson
