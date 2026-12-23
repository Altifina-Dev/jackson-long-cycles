import Jackson.Overlap
import Jackson.Moves
import Jackson.Entrance

/-! The two shortest approaches and one-vertex growth, §6.1–2. -/

namespace Jackson.Packing

open Finset
open scoped Classical

variable {V : Type*} {G : V → V → Prop} {S K : Finset V}
    {k M : ℕ} {a r r₁ r₂ v z : V} {p q : List V}

/-- The path test at one of the two roots. -/
def Short (G : V → V → Prop) (S : Finset V) (k : ℕ) (r z : V) : Prop :=
  ∀ p, Path G S r z p → p.length ≤ k + 1

structure Roots (G : V → V → Prop) (S : Finset V) (k : ℕ) (r₁ r₂ : V) : Prop where
  first : r₁ ∈ S
  second : r₂ ∈ S
  bound : ∀ z ∈ S, (outNeighbors G S z).card < k →
    Short G S k r₁ z ∨ Short G S k r₂ z

/-- The consequence of the group paths used here, with the contact group as E. -/
def LongContacts (G : V → V → Prop) (K : Finset V) (k : ℕ) : Prop :=
  ∀ a ∈ K, ∃ E : Finset V, E.card ≤ 2 ∧
    ∀ v ∈ K, v ∉ E → ∃ q, Path G K a v q ∧ k + 1 < q.length

private theorem continue_entrance (hp : Entrance G S K r a (p ++ [a]))
    (ks : K ⊆ S) (hq : Path G K a v q) : Path G S r v (p ++ q) := by
  have dis : List.Disjoint p q :=
    fun x hx hx' => hp.early x hx (hq.inside x hx')
  have hn := (List.nodup_append'.mp hp.nodup).1
  have hc := List.isChain_append.mp hp.chain
  refine ⟨List.nodup_append'.mpr ⟨hn, hq.nodup, dis⟩,
    hc.1.append hq.chain ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have ya : a = y := by simpa [hq.first] using hy
    subst y
    exact hc.2.2 x hx a (by simp)
  · intro x hx
    exact (List.mem_append.mp hx).elim
      (fun h => hp.inside x (List.mem_append_left _ h)) (fun h => ks (hq.inside x h))
  · simpa [List.head?_append, hq.first] using hp.first
  · simp [List.getLast?_append, hq.last]

/-- A shortest approach to K. Any vertex on the earlier part with a child
in K immediately precedes the contact. -/
private theorem shortest (strong : Strong G S) (ks : K ⊆ S) (ne : K.Nonempty)
    (hr : r ∈ S) :
    ∃ (a : V) (p : List V), Entrance G S K r a (p ++ [a]) ∧
      ∀ z ∈ p, (∃ x ∈ K, G z x) → p.getLast? = some z := by
  let test := fun n : ℕ => ∃ a ∈ K, ∃ p, Path G S r a p ∧ p.length = n
  obtain ⟨u, uk⟩ := ne
  obtain ⟨t, ht⟩ := strong r hr u (ks uk)
  have ex : ∃ n, test n := ⟨_, u, uk, t, ht, rfl⟩
  obtain ⟨a, ak, l, hl, size⟩ := Nat.find_spec ex
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp hl.last
  have minimal : ∀ x ∈ K, ∀ q, Path G S r x q → (p ++ [a]).length ≤ q.length := by
    intro x xk q hq
    rw [size]
    exact Nat.find_min' ex ⟨x, xk, q, hq, rfl⟩
  have outside : ∀ z ∈ p, z ∉ K := by
    intro z zp zk
    obtain ⟨l, t, rfl⟩ := List.mem_iff_append.mp zp
    have h : Path G S r a (l ++ z :: (t ++ [a])) := by simpa using hl
    have := minimal z zk _ h.through
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  refine ⟨a, p, ⟨hl, ak, ?_⟩, ?_⟩
  · intro z hz zk
    exact List.mem_singleton.mp ((List.mem_append.mp hz).resolve_left (fun h => outside z h zk))
  intro z zp child
  obtain ⟨x, xk, e⟩ := child
  obtain ⟨l, t, rfl⟩ := List.mem_iff_append.mp zp
  have h : Path G S r a (l ++ z :: (t ++ [a])) := by simpa using hl
  have fresh : x ∉ l ++ [z] := by
    intro hx
    apply outside x _ xk
    rw [show l ++ z :: t = (l ++ [z]) ++ t by simp]
    exact List.mem_append_left _ hx
  have := minimal x xk _ (h.through.snoc (ks xk) e fresh)
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  simp [ht]

/-- One root excludes at most two vertices of K from the choice of v.
Every exterior child under its path test that points back into K is then
the same vertex, namely the last vertex before first contact. -/
private theorem one_root (strong : Strong G S) (ks : K ⊆ S) (ne : K.Nonempty)
    (hr : r ∈ S) (long : LongContacts G K k) :
    ∃ (E : Finset V) (w : Option V), E.card ≤ 2 ∧
      ∀ v ∈ K, v ∉ E → ¬ Short G S k r v ∧
        ∀ z ∈ S, z ∉ K → G v z → (∃ x ∈ K, G z x) → Short G S k r z → w = some z := by
  obtain ⟨a, p, hp, last⟩ := shortest strong ks ne hr
  obtain ⟨E, size, paths⟩ := long a hp.target
  refine ⟨E, p.getLast?, size, ?_⟩
  intro v vk ve
  obtain ⟨q, hq, big⟩ := paths v vk ve
  have path := continue_entrance hp ks hq
  constructor
  · intro h
    have := h _ path
    rw [List.length_append] at this
    omega
  intro z zs zk e child short
  apply last z _ child
  by_contra miss
  have fresh : z ∉ p ++ q := fun hz =>
    zk (hq.inside z ((List.mem_append.mp hz).resolve_left miss))
  have := short _ (path.snoc zs e fresh)
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  omega

variable [DecidableEq V] {U H R Y : Finset V} {f : V → V}

/-- Removing the two contact groups suffices to leave only vertices of
outdegree at least k. The sets may coincide. -/
theorem Roots.full_outside_contacts (roots : Roots G S k r₁ r₂)
    (strong : Strong G S) (ks : K ⊆ S) (ne : K.Nonempty) (long : LongContacts G K k) :
    ∃ E : Finset V, E.card ≤ 4 ∧ ∀ v ∈ K, v ∉ E → k ≤ (outNeighbors G S v).card := by
  obtain ⟨E₁, _, size₁, h₁⟩ := one_root strong ks ne roots.first long
  obtain ⟨E₂, _, size₂, h₂⟩ := one_root strong ks ne roots.second long
  refine ⟨E₁ ∪ E₂, (card_union_le _ _).trans (by omega), ?_⟩
  intro v vk ve
  by_contra! h
  rcases roots.bound v (ks vk) h with h | h
  · exact (h₁ v vk (fun hm => ve (mem_union_left _ hm))).1 h
  · exact (h₂ v vk (fun hm => ve (mem_union_right _ hm))).1 h

private theorem pick_full (roots : Roots G S k r₁ r₂)
    (strong : Strong G S) (ks : K ⊆ S) (long : LongContacts G K k)
    (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (rs : R ⊆ S) (many : 4 < (R ∩ K).card)
    (back : ∀ z ∈ R, ∃ x ∈ K, G z x) :
    ∃ v ∈ R ∩ K, (outNeighbors G S v ∩ deficient G S (R ∩ Y) k).card ≤ 2 := by
  have ne : K.Nonempty := (card_pos.mp (by omega : 0 < (R ∩ K).card)).mono inter_subset_right
  obtain ⟨E₁, w₁, size₁, h₁⟩ := one_root strong ks ne roots.first long
  obtain ⟨E₂, w₂, size₂, h₂⟩ := one_root strong ks ne roots.second long
  have ns : ¬ R ∩ K ⊆ E₁ ∪ E₂ := by
    intro sub
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨v, hv, no⟩ := not_subset.mp ns
  have vk := (mem_inter.mp hv).2
  have a := (h₁ v vk (fun hm => no (mem_union_left _ hm))).2
  have b := (h₂ v vk (fun hm => no (mem_union_right _ hm))).2
  let T := outNeighbors G S v ∩ deficient G S (R ∩ Y) k
  let hit := fun w : Option V => T.filter (fun z => w = some z)
  have unique : ∀ w, (hit w).card ≤ 1 := by
    intro w
    apply card_le_one.mpr
    intro x hx y hy
    exact Option.some.inj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sub : T ⊆ hit w₁ ∪ hit w₂ := by
    intro z hz
    obtain ⟨he, hd⟩ := mem_inter.mp hz
    obtain ⟨_, e⟩ := mem_outNeighbors.mp he
    obtain ⟨hy, low⟩ := mem_filter.mp hd
    have zr := (mem_inter.mp hy).1
    have zk : z ∉ K := fun h => (full z h).not_gt low
    rcases roots.bound z (rs zr) low with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, a z (rs zr) zk e (back z zr) h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, b z (rs zr) zk e (back z zr) h⟩)
  exact ⟨v, hv, (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (unique w₁) (unique w₂)))⟩

/-- Finite form of the growth lemma. The two numerical margins ensure a
child in K for every possible end, and more than four possible ends in K.
The contacts are found in the ambient graph S, even when U is a proper subset. -/
theorem grow (orient : Oriented G) (strong : Strong G S)
    (roots : Roots G S k r₁ r₂) (long : LongContacts G K k)
    (pos : 1 ≤ M) (degree : ∀ v ∈ S, k + 1 ≤ (outNeighbors G S v).card + M)
    (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (ku : K ⊆ U) (us : U ⊆ S) (init : Valid G H U f)
    (size : U.card + M ≤ 2 * k)
    (exterior : (U \ K).card + M ≤ k)
    (starts : 3 * ((U \ K).card + 4) + 2 * k < 4 * H.card) :
    ∃ z ∈ S \ U, ∃ q, Valid G H (insert z U) q := by
  by_contra fail
  obtain ⟨P, R, Y, b, pu, hp, rp, hy, yp, budget, count, children⟩ :=
    common_children (cap := 2 * k - M) orient init (by omega) fail
  have ru := rp.trans pu
  have rs := ru.trans us
  have many : 4 < (R ∩ K).card := by
    have h₁ := card_le_card hp
    have h₂ := card_le_card hy
    have h₃ := card_le_card (sdiff_subset_sdiff_left K ru)
    have h₄ := card_sdiff_add_card_inter R K
    omega
  have back : ∀ z ∈ R, ∃ x ∈ K, G z x := by
    intro z zr
    by_contra none
    have sub : outNeighbors G S z ⊆ U \ K := by
      intro x hx
      exact mem_sdiff.mpr ⟨pu (yp (children z zr hx)),
        fun xk => none ⟨x, xk, (mem_outNeighbors.mp hx).2⟩⟩
    have h₁ := card_le_card sub
    have h₂ := degree z (rs zr)
    omega
  obtain ⟨v, hv, few⟩ := pick_full (Y := Y) roots strong (ku.trans us) long full rs many back
  have size' : 2 * Y.card + M ≤ (R ∩ Y).card + 2 * k := by
    have h₁ := card_union_add_card_inter R Y
    have h₂ := card_le_card (union_subset rp yp)
    omega
  obtain ⟨vr, vk⟩ := mem_inter.mp hv
  apply overlap_impossible orient pos inter_subset_right size' _ _ (full v vk) (children v vr) few
  · intro x hx
    have := degree x (rs (mem_inter.mp hx).1)
    omega
  · exact fun x hx => children x (mem_inter.mp hx).1

/-- Repeated growth reaches any admissible target order, without losing any
vertex of the initial support or changing the starts. -/
theorem grow_to (orient : Oriented G) (strong : Strong G S)
    (roots : Roots G S k r₁ r₂) (long : LongContacts G K k)
    (pos : 1 ≤ M) (degree : ∀ v ∈ S, k + 1 ≤ (outNeighbors G S v).card + M)
    (full : ∀ v ∈ K, k ≤ (outNeighbors G S v).card)
    (ku : K ⊆ U) (us : U ⊆ S) (init : Valid G H U f)
    {N : ℕ} (ge : U.card ≤ N) (size : N + M ≤ 2 * k + 1)
    (exterior : N + M ≤ k + K.card + 1)
    (starts : 3 * (N + 3) + 2 * k < 4 * H.card + 3 * K.card) :
    ∃ T, U ⊆ T ∧ T ⊆ S ∧ T.card = N ∧ ∃ q, Valid G H T q := by
  induction N, ge using Nat.le_induction with
  | base => exact ⟨U, Subset.rfl, us, rfl, f, init⟩
  | succ n _ ih =>
    obtain ⟨T, ut, ts, count, q, valid⟩ := ih (by omega) (by omega) (by omega)
    have kt := ku.trans ut
    have diff := card_sdiff_add_card_eq_card kt
    obtain ⟨z, hz, r, hr⟩ := grow orient strong roots long pos degree full kt ts valid
      (by omega) (by omega) (by omega)
    obtain ⟨zs, fresh⟩ := mem_sdiff.mp hz
    exact ⟨insert z T, ut.trans (subset_insert _ _), insert_subset_iff.mpr ⟨zs, ts⟩,
      by rw [card_insert_of_notMem fresh, count], r, hr⟩

variable {P B : Finset V} {L : V → List V} {mate : V → V}

/-- Initially, the only finished rows are the remaining singletons outside
B and the two-vertex rows from B to nonstarts of K. -/
def Ready (K H B : Finset V) (L : V → List V) (x : V) : Prop :=
  (x ∉ B ∧ L x = [x]) ∨ (x ∈ B ∧ ∃ y ∈ K \ H, L x = [x, y])

noncomputable def waiting (K H B : Finset V) (L : V → List V) : Finset V :=
  H.filter (fun x => ¬ Ready K H B L x)

def vertices (T : Finset V) (L : V → List V) : Finset V :=
  T.biUnion fun x => (L x).toFinset

theorem Rows.vertex_count (h : Rows G H P f L) {T : Finset V} (th : T ⊆ H) :
    (vertices T L).card = ∑ x ∈ T, (L x).length := by
  have pair : (T : Set V).PairwiseDisjoint (fun x => (L x).toFinset) := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun _ xv yv =>
      h.disjoint (th hx) (th hy) ne (List.mem_toFinset.mp xv) (List.mem_toFinset.mp yv)
  rw [vertices, card_biUnion pair]
  apply sum_congr rfl
  intro x hx
  obtain ⟨_, hp⟩ := h.paths x (th hx)
  exact List.toFinset_card_of_nodup hp.nodup

theorem Rows.support (h : Rows G H P f L) : vertices H L = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hx⟩ := mem_biUnion.mp hx
    obtain ⟨_, hp⟩ := h.paths y hy
    exact hp.inside _ (List.mem_toFinset.mp hx)
  intro hx
  obtain ⟨y, hy, mem⟩ := h.cover _ hx
  exact mem_biUnion.mpr ⟨y, hy, List.mem_toFinset.mpr mem⟩

private theorem Rows.bad_pairs (h : Rows G H P f L) (K : Finset V) :
    (H.filter (fun x => ∃ a, L x = [x, a] ∧ a ∉ K)).card ≤ (P \ K).card := by
  let last := fun x => (L x).getLast?.getD x
  have info : ∀ x ∈ H.filter (fun x => ∃ a, L x = [x, a] ∧ a ∉ K),
      x ∈ H ∧ last x ∈ L x ∧ last x ∉ K := by
    intro x hx
    obtain ⟨xh, a, eq, no⟩ := mem_filter.mp hx
    exact ⟨xh, by simp [last, eq], by simpa [last, eq] using no⟩
  apply card_le_card_of_injOn last
  · intro x hx
    obtain ⟨xh, xl, no⟩ := info x hx
    obtain ⟨_, hp⟩ := h.paths x xh
    exact mem_sdiff.mpr ⟨hp.inside _ xl, no⟩
  · intro x hx y hy eq
    obtain ⟨xh, xl, _⟩ := info x hx
    obtain ⟨yh, yl, _⟩ := info y hy
    exact h.unique x xh y yh _ xl (eq.symm ▸ yl)

/-- The charging bound for the waiting list. A row longer than its base
length is charged to its extra vertices, and an otherwise unfinished pair
is charged to its exterior second vertex. -/
theorem Rows.waiting_bound (h : Rows G H P f L) (base : Base G K H B mate)
    (active : B ⊆ (P \ H).image f) :
    (vertices (waiting K H B L) L).card ≤ 5 * (P \ K).card := by
  let extra := fun x => (L x).length - (1 + if x ∈ B then 1 else 0)
  let bad := fun x => ∃ a, L x = [x, a] ∧ a ∉ K
  have splitLen : ∀ x ∈ H,
      (L x).length = (1 + if x ∈ B then 1 else 0) + extra x := by
    intro x hx
    dsimp [extra]
    split
    · rename_i xb
      have := h.long_pair base active xb
      omega
    · obtain ⟨_, hp⟩ := h.paths x hx
      have := List.length_pos_iff.mpr hp.ne_nil
      omega
  have total : P.card = K.card + ∑ x ∈ H, extra x := by
    have a := h.vertex_count (T := H) Subset.rfl
    rw [h.support, sum_congr rfl splitLen, sum_add_distrib, sum_add_distrib,
      ← sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones,
      filter_mem_eq_inter, inter_eq_right.mpr base.paired, ← base.size] at a
    exact a
  have charge : ∀ x ∈ H,
      (if ¬ Ready K H B L x then (L x).length else 0) ≤
      extra x + extra x + extra x + (if bad x then 2 else 0) := by
    intro x hx
    split
    · rename_i unfinished
      have len := splitLen x hx
      by_cases over : 0 < extra x
      · split at len <;> omega
      obtain ⟨_, hp⟩ := h.paths x hx
      by_cases xb : x ∈ B
      · rw [ite_eq_left xb] at len
        have two : (L x).length = 2 := by omega
        obtain ⟨a, y, eq⟩ := List.length_eq_two.mp two
        have ax : a = x := by simpa [eq] using hp.first
        subst a
        have chain := h.follows x hx
        rw [eq] at chain
        have yh := (List.isChain_cons_cons.mp chain).1.2
        have miss : y ∉ K :=
          fun yk => unfinished (.inr ⟨xb, y, mem_sdiff.mpr ⟨yk, yh⟩, eq⟩)
        have isBad : bad x := ⟨y, eq, miss⟩
        rw [ite_eq_left isBad]
        omega
      rw [ite_eq_right xb] at len
      obtain ⟨y, eq⟩ := List.length_eq_one_iff.mp (by omega : (L x).length = 1)
      have yx : y = x := by simpa [eq] using hp.first
      exact (unfinished (.inl ⟨xb, by rwa [yx] at eq⟩)).elim
    · exact Nat.zero_le _
  have pay := sum_le_sum charge
  rw [← sum_filter, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_const_nat (fun _ _ => rfl : ∀ x ∈ H.filter bad, (fun _ => 2 : V → ℕ) x = 2)] at pay
  have outside : (H.filter bad).card ≤ (P \ K).card := h.bad_pairs K
  have diff : P.card ≤ (P \ K).card + K.card := card_le_card_sdiff_add_card
  have sub : waiting K H B L ⊆ H := filter_subset _ _
  rw [h.vertex_count sub, waiting]
  omega

end Jackson.Packing
