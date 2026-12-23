import Jackson.ExactDescent

/-!
# The added source and the list representation

Use `none` for s and `some x` for each vertex x of W. The path in the
enlarged graph is the list in the minimum with s inserted at its beginning.
Both versions of the minimum quantify over the same candidates.
-/

namespace Jackson.ExactDescent
open Finset
variable {V : Type*} {G : V → V → Prop} {W S : Finset V} {α : V → ℕ}
  {d A C : ℕ} {u r x : V} {p t : List V} {w : Option V} {P l : List (Option V)}

def arc (G : V → V → Prop) (α : V → ℕ) (A : ℕ) : Option V → Option V → Prop
  | _, none => False
  | none, some x => α x = A
  | some z, some x => G z x

def fromSource (p : List V) := none :: p.map some

theorem oriented (ho : Oriented G) (α : V → ℕ) (A : ℕ) : Oriented (arc G α A) := by
  rintro (_ | x) (_ | y) e e' <;> first | exact ho e e' | exact e | exact e'

@[simp] theorem fromSource_length : (fromSource p).length = p.length + 1 := by
  simp [fromSource]

@[simp] theorem fromSource_last : (fromSource p).getLast? = some p.getLast? := by
  simp only [fromSource,List.getLast?_cons,List.getLast?_map]
  cases p.getLast? <;> rfl

theorem sends_iff : Sends G α A p x ↔ arc G α A p.getLast? (some x) := by
  unfold Sends
  cases p.getLast? <;> rfl

theorem fromSource_prefix (h : t <+: p) : fromSource t <+: fromSource p := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨q.map some,by simp [fromSource]⟩

theorem prefix_decode (h : l ++ [w] <+: fromSource p) :
    ∃ t, t <+: p ∧ t.length = l.length ∧ t.getLast? = w := by
  have eq : fromSource (p.take l.length) = l ++ [w] := by
    simpa [fromSource, List.map_take] using (List.prefix_iff_eq_take.mp h).symm
  have len := congrArg List.length eq
  have last := congrArg List.getLast? eq
  exact ⟨_,List.take_prefix l.length p,by simpa only [fromSource_length,List.length_append,
    List.length_singleton,Nat.add_right_cancel_iff] using len,by simpa using last⟩

variable [DecidableEq V]

def enlarged (W : Finset V) : Finset (Option V) := insert none (W.image some)

@[simp] theorem mem_enlarged : some x ∈ enlarged W ↔ x ∈ W := by
  simp [enlarged]

theorem start_iff : Start G W α A p ↔
    Path (arc G α A) (enlarged W) none p.getLast? (fromSource p) := by
  constructor
  · rintro (rfl | ⟨a,b,hp,ha⟩)
    · exact Path.singleton (mem_insert_self _ _)
    have hq : Path (arc G α A) (enlarged W) (some a) (some b) (p.map some) := by
      refine ⟨hp.nodup.map (fun _ _ h => Option.some.inj h), (List.isChain_map _).mpr hp.chain, ?_,
        by rw [List.head?_map,hp.first]; rfl, by rw [List.getLast?_map,hp.last]; rfl⟩
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact mem_enlarged.mpr (hp.inside v hv)
    rw [hp.last]
    exact hq.cons (mem_insert_self _ _) ha (by simp)
  intro hp
  cases p with
  | nil => exact .inl rfl
  | cons a t =>
    obtain ⟨e,chain⟩ := List.isChain_cons_cons.mp hp.chain
    refine .inr ⟨a,(a :: t).getLast (by simp),⟨?_,?_,?_,rfl,List.getLast?_eq_some_getLast _⟩,e⟩
    · exact List.Nodup.of_map some (List.nodup_cons.mp hp.nodup).2
    · exact (List.isChain_map some (R := arc G α A)).mp chain
    intro z hz
    exact mem_enlarged.mp (hp.inside _ (.tail _ (List.mem_map.mpr ⟨z,hz,rfl⟩)))

omit [DecidableEq V] in
private theorem as_map {s : List (Option V)} (h : none ∉ s) : ∃ t : List V, s = t.map some := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons a q ih =>
    obtain ⟨t,ht⟩ := ih (fun hm => h (.tail _ hm))
    cases a with
    | none => exact (h (.head _)).elim
    | some a => exact ⟨a :: t,by simp [ht]⟩

theorem decode (hp : Path (arc G α A) (enlarged W) none w P) :
    ∃ p, P = fromSource p ∧ w = p.getLast? ∧ Start G W α A p := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hp.first
  obtain ⟨p,rfl⟩ := as_map hp.nodup.notMem
  have he : w = p.getLast? := Option.some.inj (hp.last.symm.trans fromSource_last)
  exact ⟨p,rfl,he,start_iff.mpr (he ▸ hp)⟩

theorem source_score (ht : Target G W r α d A)
    (hp : Path (arc G α A) (enlarged W) none w P) :
    P.length + A - 1 ≤ 2*d-1 := by
  obtain ⟨p,rfl,_,h⟩ := decode hp
  rw [fromSource_length]
  have := h.bound ht
  omega

/-- Literal path version of the minimization, with the source counted
in the path order. A prefix ending at w has order l.length + 1. -/
structure Admissible (G : V → V → Prop) (W : Finset V) (α : V → ℕ) (d A C : ℕ)
    (S : Finset V) (u : V) (P : List (Option V)) : Prop where
  sub : S ⊆ W
  strong : Strong G S
  target : u ∈ S
  path : ∃ w, Path (arc G α A) (enlarged W) none w P
  avoids : ∀ a ∈ S, some a ∉ P
  cover : ∀ z ∈ enlarged W, ∀ b ∈ S, arc G α A z (some b) → z ∈ S.image some ∨ z ∈ P
  test : ∀ ⦃l w x q⦄, l ++ [w] <+: P → arc G α A w (some x) → Path G S x u q →
    A + l.length + q.length ≤ d
  extra : C < A → ∀ ⦃x q⦄, 0 < α x → Path G S x u q → α x + q.length ≤ d

theorem qualifies_iff :
    Qualifies G W α d A C S u p ↔ Admissible G W α d A C S u (fromSource p) := by
  constructor
  · intro h
    refine ⟨h.sub,h.strong,h.target,⟨_,start_iff.mp h.start⟩,?_,?_,?_,h.extra⟩
    · intro a ha hm
      exact h.avoids a (by simpa [fromSource] using hm) ha
    · rintro (_ | z) hz b hb e
      · exact .inr (.head _)
      simpa [fromSource] using h.cover z (mem_enlarged.mp hz) b hb e
    intro l w x q hpre e hp
    obtain ⟨t,ht,len,rfl⟩ := prefix_decode hpre
    rw [← len]
    exact h.test ht (sends_iff.mpr e) hp
  intro h
  obtain ⟨w,hw⟩ := h.path
  have ew : w = p.getLast? := Option.some.inj (hw.last.symm.trans fromSource_last)
  refine ⟨h.sub,h.strong,h.target,start_iff.mpr (ew ▸ hw),?_,?_,?_,h.extra⟩
  · intro a hm ha
    exact h.avoids a ha (by simpa [fromSource] using hm)
  · intro z hz b hb e
    simpa [fromSource] using h.cover (some z) (mem_enlarged.mpr hz) b hb e
  intro t x q hpre e hq
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp (fromSource_last (p := t))
  have len := congrArg List.length hl
  have ht := fromSource_prefix hpre
  rw [hl] at ht
  have := h.test ht (sends_iff.mp e) hq
  simp only [fromSource_length,List.length_append,List.length_singleton] at len
  omega

/-- A trimmed minimum among all paths in the enlarged graph. -/
theorem source_minimum (ht : Target G W r α d A) (C : ℕ) :
    ∃ S u p, Admissible G W α d A C S u (fromSource p) ∧ Trimmed G α A S p ∧
      ∀ T v P, Admissible G W α d A C T v P → S.card ≤ T.card := by
  obtain ⟨S,u,p,h,hm,tr⟩ := minimum ht C
  refine ⟨S,u,p,qualifies_iff.mp h,tr,?_⟩
  intro T v P hP
  obtain ⟨w,hw⟩ := hP.path
  obtain ⟨t,rfl,_,_⟩ := decode hw
  exact hm (qualifies_iff.mpr hP)

end Jackson.ExactDescent
