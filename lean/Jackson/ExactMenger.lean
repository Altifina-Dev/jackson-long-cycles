import Jackson.SubstitutionHall

/-!
# Directed vertex Menger, §1 of the 17 December manuscript

We give the full min–max equality. The ambient type need not be finite.
A fresh source is added as none, so the construction also works if all
vertices of the original type occur in the given finite graph. Its copies
in the finite Hall argument are indexed by Fin n.
-/

namespace Jackson.Menger

open Finset
variable {V : Type*} {G : V → V → Prop} {S A B F : Finset V}
    {x y : V} {p : List V} {n : ℕ} {P : List V → Prop}

/-- Both endpoints count as vertices of the path. -/
def Joins (G : V → V → Prop) (S A B : Finset V) (p : List V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Path G S x y p

/-- Pairwise vertex-disjoint witnesses for a list predicate. -/
def Packed (P : List V → Prop) (n : ℕ) : Prop :=
  ∃ p : Fin n → List V, (∀ i, P (p i)) ∧ ∀ i j, i ≠ j → List.Disjoint (p i) (p j)

/-- Any vertex of S may be used, including endpoints. -/
def Cut (S : Finset V) (P : List V → Prop) (F : Finset V) : Prop :=
  F ⊆ S ∧ ∀ p, P p → ∃ v ∈ p, v ∈ F

/-- Each common vertex supplies the singleton path and must be deleted. -/
theorem singleton (hx : x ∈ S) (ha : x ∈ A) (hb : x ∈ B) :
    Joins G S A B [x] ∧ ∀ F, Cut S (Joins G S A B) F → x ∈ F := by
  have h : Joins G S A B [x] := ⟨x,ha,x,hb,Path.singleton hx⟩
  refine ⟨h,?_⟩
  intro F hf
  obtain ⟨v,hv,hm⟩ := hf.2 _ h
  exact List.mem_singleton.mp hv ▸ hm

theorem packed_le_cut (pack : Packed P n) (cut : Cut S P F) : n ≤ F.card := by
  classical
  obtain ⟨p,hp,dis⟩ := pack
  choose v hv hm using fun i => cut.2 _ (hp i)
  have inj : Function.Injective v := by
    intro i j he
    by_contra hn
    exact dis i j hn (hv i) (he.symm ▸ hv j)
  have le := card_le_card_of_injOn v (s := univ) (t := F)
    (fun i _ => hm i) inj.injOn
  rwa [card_univ, Fintype.card_fin] at le

private def extension (G : V → V → Prop) (A : Finset V) : Option V → Option V → Prop
  | none, some y => y ∈ A
  | some x, some y => G x y
  | _, none => False

variable [DecidableEq V]

private theorem lift_path (hp : Path G S x y p) (A : Finset V) :
    Path (extension G A) (S.image some) (some x) (some y) (p.map some) := by
  refine ⟨hp.nodup.map (Option.some_injective _), (List.isChain_map _).mpr hp.chain,
    ?_,by simp [hp.first],by simp [hp.last]⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact mem_image_of_mem _ (hp.inside v hv)

private theorem project_list (l : List (Option V)) (inside : ∀ a ∈ l, a ∈ S.image some) :
    ∃ p, List.map some p = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨v,_,rfl⟩ := mem_image.mp (inside a (.head _))
    obtain ⟨p,rfl⟩ := ih (fun u hu => inside u (.tail _ hu))
    exact ⟨v :: p,rfl⟩

private theorem project_path {a b : Option V} {l : List (Option V)}
    (hp : Path (extension G A) (S.image some) a b l)
    (ha : extension G A none a) (hb : b ∈ B.image some) :
    ∃ p, p.map some = l ∧ Joins G S A B p := by
  obtain ⟨p,rfl⟩ := project_list l hp.inside
  obtain ⟨x,_,rfl⟩ := mem_image.mp hp.start_in
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  refine ⟨p,rfl,x,ha,y,hy,List.Nodup.of_map _ hp.nodup,
    (List.isChain_map (R := extension G A) some).mp hp.chain,?_,?_,?_⟩
  · intro v hv
    simpa using hp.inside (some v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
  · have h := hp.first
    rw [List.head?_map] at h
    cases he : p.head? <;> simp [he] at h ⊢
    exact h
  · have h := hp.last
    rw [List.getLast?_map] at h
    cases he : p.getLast? <;> simp [he] at h ⊢
    exact h

/-- The nontrivial inequality. A small cut would contradict the hypothesis
at the corresponding set of ordinary vertices. -/
theorem packing_of_no_cut (avoid : ∀ F ⊆ S, F.card < n → ¬Cut S (Joins G S A B) F) :
    Packed (Joins G S A B) n := by
  have robust : Substitution.Survives (extension G A) (S.image some) (B.image some) none n := by
    intro U _ small
    let F := S.filter (fun v => some v ∈ U)
    have size : F.card < n := by
      apply lt_of_le_of_lt _ small
      apply card_le_card_of_injOn some _ (Option.some_injective _).injOn
      exact fun _ h => (mem_filter.mp h).2
    have clear : ∃ p, Joins G S A B p ∧ ∀ v ∈ p, v ∉ F := by
      by_contra! h
      exact avoid F (filter_subset _ _) size ⟨filter_subset _ _,h⟩
    obtain ⟨p,⟨x,hx,y,hy,hp⟩,off⟩ := clear
    have lift := lift_path hp A
    refine ⟨some x,some y,p.map some,hx,{lift with inside := ?_},mem_image_of_mem _ hy⟩
    intro u hu
    refine mem_sdiff.mpr ⟨lift.inside _ hu,?_⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact fun h => off v hv (mem_filter.mpr ⟨hp.inside _ hv,h⟩)
  obtain ⟨L⟩ := Substitution.links (G := extension G A) (B := S.image some)
    (R := B.image some) (fun _ : Fin n => none) (fun _ => by rwa [Fintype.card_fin])
  choose p eq good using fun i => project_path (L.valid i) (L.initial i) (L.terminal i)
  refine ⟨p,good,?_⟩
  intro i j ne v hi hj
  apply L.dis i j ne (a := some v)
  · rw [← eq i]
    exact List.mem_map.mpr ⟨v,hi,rfl⟩
  · rw [← eq j]
    exact List.mem_map.mpr ⟨v,hj,rfl⟩

/-- Directed vertex Menger for sets, with a maximum family and minimum
cut of the same size. This includes empty sets and overlapping sets. -/
theorem sets (G : V → V → Prop) (S A B : Finset V) :
    ∃ n : ℕ, Packed (Joins G S A B) n ∧ (∀ m, Packed (Joins G S A B) m → m ≤ n) ∧
      (∃ F, Cut S (Joins G S A B) F ∧ F.card = n) ∧
      ∀ F, Cut S (Joins G S A B) F → n ≤ F.card := by
  classical
  have full : Cut S (Joins G S A B) S := by
    refine ⟨Subset.rfl,?_⟩
    rintro p ⟨x,_,y,_,hp⟩
    exact ⟨x,hp.start_mem,hp.start_in⟩
  have exists_min : ∃ n, ∃ F, Cut S (Joins G S A B) F ∧ F.card = n := ⟨_,S,full,rfl⟩
  let n := Nat.find exists_min
  obtain ⟨F,cut,eq⟩ := Nat.find_spec exists_min
  have least (U) (hu : Cut S (Joins G S A B) U) : n ≤ U.card :=
    Nat.find_min' exists_min ⟨U,hu,rfl⟩
  have packed : Packed (Joins G S A B) n :=
    packing_of_no_cut fun U _ small hc => small.not_ge (least U hc)
  exact ⟨n,packed,fun _ pack => (packed_le_cut pack cut).trans eq.le,⟨F,cut,eq⟩,least⟩

/-- A terminal cut must avoid both ends and meet each complete path. -/
def TerminalCut (G : V → V → Prop) (S : Finset V) (x y : V) (F : Finset V) : Prop :=
  F ⊆ S ∧ x ∉ F ∧ y ∉ F ∧ ∀ p, Path G S x y p → ∃ v ∈ p, v ∈ F

/-- Only internal vertices are compared for disjointness. -/
def Interior (G : V → V → Prop) (S : Finset V) (x y : V) (p : List V) : Prop :=
  Path G S x y (x :: (p ++ [y]))

omit [DecidableEq V] in
theorem split_terminal (ne : x ≠ y) (hp : Path G S x y p) :
    ∃ l, p = x :: (l ++ [y]) := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hp.first
  have hn : l ≠ [] := by
    intro h
    subst l
    exact ne (by simpa using hp.last)
  have last := hp.last
  rw [List.getLast?_cons_of_ne_nil hn] at last
  obtain ⟨q,rfl⟩ := List.getLast?_eq_some_iff.mp last
  exact ⟨q,rfl⟩

theorem terminal_cut_iff (ne : x ≠ y) :
    TerminalCut G S x y F ↔ Cut ((S.erase x).erase y) (Interior G S x y) F := by
  constructor
  · rintro ⟨sub,offx,offy,meet⟩
    refine ⟨fun v hv => mem_erase.mpr ⟨fun he => offy (he ▸ hv),
      mem_erase.mpr ⟨fun he => offx (he ▸ hv),sub hv⟩⟩,?_⟩
    intro q hq
    obtain ⟨v,hv,hm⟩ := meet _ hq
    have mem := (List.mem_cons.mp hv).resolve_left (fun he => offx (he ▸ hm))
    exact ⟨v,(List.mem_append.mp mem).resolve_right
      (fun hh => offy (List.mem_singleton.mp hh ▸ hm)),hm⟩
  · rintro ⟨sub,meet⟩
    refine ⟨sub.trans ((erase_subset _ _).trans (erase_subset _ _)),
      fun h => notMem_erase _ _ (mem_erase.mp (sub h)).2,fun h => notMem_erase _ _ (sub h),?_⟩
    intro q hq
    obtain ⟨l,rfl⟩ := split_terminal ne hq
    obtain ⟨v,hv,hm⟩ := meet l hq
    exact ⟨v,.tail _ (List.mem_append_left _ hv),hm⟩

/-- Delete both terminals. The interior starts at a child of x and
finishes at a parent of y. A two-edge path has a singleton interior. -/
theorem interior_iff (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (no : ¬G x y) :
    let H := (S.erase x).erase y
    Interior G S x y p ↔ Joins G H (outNeighbors G H x) (inNeighbors G H y) p := by
  intro H
  constructor
  · intro hp
    unfold Interior at hp
    have nonempty : p ≠ [] := by
      intro he
      subst p
      exact no (List.isChain_cons_cons.mp hp.chain).1
    have head : ∃ a, p.head? = some a := by
      cases p with
      | nil => exact (nonempty rfl).elim
      | cons a t => exact ⟨a,rfl⟩
    obtain ⟨a,ha⟩ := head
    let b := p.getLast nonempty
    have hb : p.getLast? = some b := List.getLast?_eq_getLast_of_ne_nil nonempty
    have off := List.nodup_cons.mp hp.nodup
    have dist := List.nodup_append'.mp off.2
    have inside (v) (hv : v ∈ p) : v ∈ H := by
      have hm := List.mem_append_left [y] hv
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨fun he => off.1 (he ▸ hm),
        hp.inside v (.tail _ hm)⟩⟩
      intro he
      exact dist.2.2 hv (List.mem_singleton.mpr he)
    have chain := List.isChain_cons.mp hp.chain
    have last := List.isChain_append.mp chain.2
    have path : Path G H a b p := ⟨dist.1,last.1,inside,ha,hb⟩
    exact ⟨a,mem_outNeighbors.mpr ⟨path.start_in,chain.1 a (by simp [List.head?_append,ha])⟩,
      b,mem_inNeighbors.mpr ⟨path.end_in,last.2.2 b (by simp [hb]) y (by simp)⟩,path⟩
  · rintro ⟨a,ha,b,hb,hp⟩
    have sub : H ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have offy : y ∉ p := fun h => notMem_erase _ _ (hp.inside y h)
    have offx : x ∉ p := fun h => notMem_erase _ _ (mem_erase.mp (hp.inside x h)).2
    exact ((hp.mono sub).snoc hy (mem_inNeighbors.mp hb).2 offy).cons hx
      (mem_outNeighbors.mp ha).2 (by simp [offx,ne])

/-- Directed vertex Menger for distinct nonadjacent terminals.
Only absence of the forward arc is needed. -/
theorem terminals (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (no : ¬G x y) :
    ∃ n : ℕ, Packed (Interior G S x y) n ∧ (∀ m, Packed (Interior G S x y) m → m ≤ n) ∧
      (∃ F, TerminalCut G S x y F ∧ F.card = n) ∧
      ∀ F, TerminalCut G S x y F → n ≤ F.card := by
  let H := (S.erase x).erase y
  have eq : Interior G S x y = Joins G H (outNeighbors G H x) (inNeighbors G H y) :=
    funext fun _ => propext (interior_iff hx hy ne no)
  simp only [terminal_cut_iff ne,eq]
  exact sets G H _ _

end Jackson.Menger
