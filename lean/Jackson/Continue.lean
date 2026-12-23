import Jackson.Regular
import Jackson.Traversal
import Jackson.Entrance

/-! A longest path with a short continuation, §4.2.
Positions are zero-based, so i counts edges from the entrance. -/

namespace Jackson

open Finset

variable {V : Type*} {G : V → V → Prop} {D J R K : Finset V}
    {r s x y p u v : V} {q l z : List V} {k t m i : ℕ}

structure Continuation (G : V → V → Prop) (D J : Finset V) (r x : V) (q : List V)
    (k t m : ℕ) (p : V) (z : List V) (R : Finset V) : Prop where
  path : Path G J r p z
  distinct : r ≠ p
  longest : ∀ l, Path G J r p l → l.length ≤ z.length
  lower : t ≤ m * z.length
  upper : z.length ≤ 3 * k
  small : m * R.card ≤ z.length
  inside : R ⊆ J
  follow : ∀ (i : ℕ) (hi : i < z.length), z.length < m * i →
    ∃ q', Path G D z[i] x q' ∧ (z.drop i <+: q') ∧
      z.length + q.length ≤ q'.length + i + 1 ∧ ∀ v ∈ q', v ∈ J → v ∈ z ∨ v ∈ R

private theorem attach_exit (sub : J ⊆ D) (exit : Path G D s x q)
    (only : ∀ v ∈ q, v ∈ J → v = s) (hp : Path G J r s l) :
    ∃ a : List V, q = s :: a ∧ Path G D r x (l ++ a) ∧ ∀ v ∈ a, v ∉ J := by
  obtain ⟨a, rfl⟩ := List.head?_eq_some_iff.mp exit.first
  have out : ∀ v ∈ a, v ∉ J := by
    intro v hv vj
    have eq := only v (.tail _ hv) vj
    exact (List.nodup_cons.mp exit.nodup).1 (eq ▸ hv)
  exact ⟨a, rfl, (hp.mono sub).continueTo exit
    (fun v hm ha => out v ha (hp.inside v hm)), out⟩

/-- In the absence of a suitably late return, leave through the last
contact of a path from the new component to the old exit vertex. -/
theorem lengthen_exit (sub : J ⊆ D) (hj : Strong G J) (hs : s ∈ J)
    (exit : Path G D s x q) (only : ∀ v ∈ q, v ∈ J → v = s)
    (kj : K ⊆ J) (ne : K.Nonempty) :
    ∃ w ∈ K, ∃ q', Path G D w x q' ∧ q.length ≤ q'.length ∧
      ∀ v ∈ q', v ∈ K → v = w := by
  obtain ⟨a, ak⟩ := ne
  obtain ⟨l, hl⟩ := hj a (kj ak) s hs
  obtain ⟨w, wk, t, path, avoid⟩ := hl.depart ak
  obtain ⟨b, eq, full, out⟩ := attach_exit sub exit only path
  refine ⟨w, wk, _, full, ?_, ?_⟩
  · simp only [eq, List.length_append, List.length_cons]
    omega
  intro v hv vk
  rcases List.mem_append.mp hv with h | h
  · exact (List.mem_cons.mp h).resolve_right (fun m => avoid v m vk)
  exact (out v h (kj vk)).elim

/-- A cycle in J can be opened in the reversed graph from x. -/
theorem cycle_bound_from_exit (strong : Strong G D)
    (cap : ∀ a l, Path G D a x l → l.length ≤ 3 * k)
    (sub : J ⊆ D) (hx : x ∈ D) (cyc : Cycle G J z) : z.length ≤ 3 * k := by
  have rev : Strong (flip G) D := by
    intro a ha b hb
    obtain ⟨l, hl⟩ := strong b hb a ha
    exact ⟨_, hl.reverse⟩
  have big : Cycle G D z := by
    obtain ⟨a, b, path, e⟩ := cyc
    exact ⟨a, b, path.mono sub, e⟩
  obtain ⟨y, l, path, len⟩ := rev.through_cycle hx big.reverse
  have upper := cap y _ path.reverse
  rw [List.length_reverse] at len upper
  exact len.trans upper

private theorem distinct_ends (hp : Path G J r p z) (long : 2 ≤ z.length) : r ≠ p := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hp.first
  intro eq
  have ne : l ≠ [] := by intro nil; simp [nil] at long
  have last := hp.last
  change ([r] ++ l).getLast? = some p at last
  rw [List.getLast?_append_of_ne_nil _ ne] at last
  exact (List.nodup_cons.mp hp.nodup).1 (List.mem_of_mem_getLast? (by simp [last, eq]))

private theorem make_continuation (sub : J ⊆ D) (exit : Path G D s x q)
    (only : ∀ v ∈ q, v ∈ J → v = s) (hm : 2 ≤ m) (ht : 2 * m ≤ t)
    (path : Path G J r p z) (longest : ∀ l, Path G J r p l → l.length ≤ z.length)
    (lower : t ≤ m * z.length) (upper : z.length ≤ 3 * k)
    (small : m * R.card ≤ z.length) (inside : R ⊆ J)
    (cont : ∀ (i : ℕ) (hi : i < z.length), z.length < m * i →
      ∃ l, Path G J z[i] s (z.drop i ++ l) ∧ ∀ v ∈ l, v ∈ R) :
    Continuation G D J r x q k t m p z R := by
  have size := Nat.le_of_mul_le_mul_left ((Nat.mul_comm m 2).le.trans (ht.trans lower))
    (by omega : 0 < m)
  refine ⟨path, distinct_ends path size, longest, lower, upper, small, inside, ?_⟩
  intro i hi step
  obtain ⟨l, hp, lr⟩ := cont i hi step
  obtain ⟨a, eq, full, out⟩ := attach_exit sub exit only hp
  refine ⟨_, full, ⟨l ++ a, (List.append_assoc _ _ _).symm⟩, ?_, ?_⟩
  · simp only [eq, List.length_append, List.length_cons, List.length_drop]
    omega
  intro v hv vj
  rcases List.mem_append.mp hv with h | h
  · exact (List.mem_append.mp h).imp (fun hm => List.drop_subset _ _ hm) (lr v)
  exact (out v h vj).elim

private theorem short_return (hj : Strong G J) (hs : s ∈ J)
    (path : Path G J r p z) (long : t ≤ z.length)
    (short : ∀ l, Path G J r s l → m * l.length < t) :
    ∃ l, Path G J r s l ∧ m * l.length ≤ z.length ∧
      ∀ i, z.length < m * i → List.Disjoint (z.drop i) l := by
  classical
  obtain ⟨a, route⟩ := hj r path.start_in s hs
  obtain ⟨w, wz, q, departure, avoid⟩ := route.depart (T := z.toFinset)
    (List.mem_toFinset.mpr path.start_mem)
  obtain ⟨l, b, rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp wz)
  have sep : List.Disjoint (l ++ w :: b) q :=
    fun y hy hq => avoid y hq (List.mem_toFinset.mpr hy)
  have head : l ++ [w] ⊆ l ++ w :: b := by
    rw [show l ++ w :: b = (l ++ [w]) ++ b by simp]
    exact List.subset_append_left _ _
  have ret := path.through.continueTo departure (fun y hy => sep (head hy))
  have small := (short _ ret).le.trans long
  refine ⟨_, ret, small, ?_⟩
  intro i hi
  have later := Nat.lt_of_mul_lt_mul_left (small.trans_lt hi)
  have order : (l ++ [w]).length ≤ i := by
    rw [List.length_append] at later
    omega
  have eq : (l ++ w :: b).take (l ++ [w]).length = l ++ [w] := by
    rw [show l ++ w :: b = (l ++ [w]) ++ b by simp, List.take_left]
  have early := Circle.prefix_suffix_disjoint path.nodup order
  rw [eq] at early
  intro y hy hm
  exact (List.mem_append.mp hm).elim (fun h => early h hy)
    (sep (List.drop_subset _ _ hy))

/-- Choose either a longest path to the exit or a longest cycle through
the entrance. In the latter case the last contact construction works even
when the exit vertex is the entrance itself. -/
theorem continuation (strong : Strong G D)
    (cap : ∀ a l, Path G D a x l → l.length ≤ 3 * k)
    (sub : J ⊆ D) (hj : Strong G J) (hr : r ∈ J) (hs : s ∈ J)
    (exit : Path G D s x q) (only : ∀ v ∈ q, v ∈ J → v = s)
    (cycle : ∃ z y, Path G J r y z ∧ G y r ∧ t ≤ z.length)
    (hm : 2 ≤ m) (ht : 2 * m ≤ t) :
    ∃ p z R, Continuation G D J r x q k t m p z R := by
  classical
  obtain ⟨a, hp, longest⟩ := Circle.longest_of_bounded (Path G J r s) List.length
    J.card (hj r hr s hs) (fun _ h => h.card_bound)
  by_cases enough : t ≤ m * a.length
  · obtain ⟨l, _, full, _⟩ := attach_exit sub exit only hp
    have upper := cap _ _ full
    rw [List.length_append] at upper
    refine ⟨s, a, ∅, make_continuation sub exit only hm ht hp longest enough (by omega)
      (by simp) (empty_subset _) ?_⟩
    intro i hi _
    exact ⟨[], by simpa using Circle.suffix_path hp hi, by simp⟩
  have short : ∀ l, Path G J r s l → m * l.length < t :=
    fun l h => (Nat.mul_le_mul_left m (longest _ h)).trans_lt (lt_of_not_ge enough)
  obtain ⟨w, y, hw, close, big⟩ := cycle
  let test := fun z => ∃ p, Path G J r p z ∧ G p r
  obtain ⟨z, ⟨p, path, e⟩, best⟩ := Circle.longest_of_bounded test List.length J.card
    ⟨w, y, hw, close⟩ (fun _ h => h.choose_spec.1.card_bound)
  have long := big.trans (best w ⟨y, hw, close⟩)
  obtain ⟨l, back, small, off⟩ := short_return hj hs path long short
  have upper := cycle_bound_from_exit strong cap sub exit.end_in (show Cycle G J z from
    ⟨r, p, path, e⟩)
  have lower := long.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < m))
  refine ⟨p, z, l.toFinset, make_continuation sub exit only hm ht path
    (fun b hb => best b ⟨p, hb, e⟩) lower upper
    ((Nat.mul_le_mul_left _ (List.toFinset_card_le _)).trans small)
    (fun _ h => back.inside _ (List.mem_toFinset.mp h)) ?_⟩
  intro i hi later
  exact ⟨l, (Circle.suffix_path path hi).append back e (off i later),
    fun _ h => List.mem_toFinset.mpr h⟩

/-- Start the exit at a vertex of the smaller set. The one additional
vertex pays for the shared endpoint at which Q was attached. -/
theorem Continuation.leave (h : Continuation G D J r x q k t m p z R)
    (sub : J ⊆ D) (kj : K ⊆ J) (away : ∀ v ∈ K, v ∉ z ∧ v ∉ R)
    (uk : u ∈ K) (hi : i < z.length) (late : z.length < m * i) (edge : G u z[i]) :
    ∃ q', Path G D u x q' ∧ z.length + q.length ≤ q'.length + i ∧
      ∀ v ∈ q', v ∈ K → v = u := by
  obtain ⟨l, path, _, len, meet⟩ := h.follow i hi late
  have dis : ∀ v ∈ K, v ∉ l := by
    intro v hv vl
    exact (meet v vl (kj hv)).elim (away v hv).1 (away v hv).2
  refine ⟨_, path.cons (sub (kj uk)) edge (dis _ uk), ?_, ?_⟩
  · rw [List.length_cons]
    omega
  intro v hv vk
  exact (List.mem_cons.mp hv).resolve_right (dis v vk)

end Jackson
