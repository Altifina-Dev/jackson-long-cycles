import Jackson.PrescribeLift

/-! The two arcs entering x prescribe the same path outside B.
Every return from B gets at least one vertex longer when lifted. -/
namespace Jackson.Rooted
open Finset
variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S B : Finset V}
    {r x y z e a b t v : V} {D n C : ℕ} {p l : List V}

structure Prescription (G : V → V → Prop) (S B : Finset V)
    (r x y z e a b t : V) (D n C : ℕ) (p : List V) : Prop
    extends Least G S B r x y z e D n C where
  high : 5 ≤ (inNeighbors G S e).card
  left : a ∈ B
  right : b ∈ B
  ne : a ≠ b
  firstEdge : G a t
  secondEdge : G b t
  route : Path G (fieldSet S r x \ B) t z p
  avoids : y ∉ p

namespace Prescription

local notation "T" => insert r (insert x B)
local notation "M" => merge G x y a b

theorem subT (h : Prescription G S B r x y z e a b t D n C p) : T ⊆ S :=
  insert_subset_iff.mpr ⟨h.root,insert_subset_iff.mpr ⟨h.parent,h.toBlock.inS⟩⟩

theorem outside (h : Prescription G S B r x y z e a b t D n C p) : y ∉ T := by
  obtain ⟨_,hr,hx⟩ := mem_field.mp h.toProfile.left_parent.1
  exact fun hy => (mem_insert.mp hy).elim hr (fun hm => (mem_insert.mp hm).elim hx h.noy)

theorem one (h : Prescription G S B r x y z e a b t D n C p) :
    ∀ i ∈ T, M i r → i = x := by
  intro i hi ed
  have he := (ed.resolve_right fun he => h.distinct he.2.symm).1
  exact he.elim (h.only _ (h.subT hi)) And.left

theorem pair (h : Prescription G S B r x y z e a b t D n C p) :
    (inNeighbors M T x).card = 2 := by
  have eq : inNeighbors M T x = {a,b} := by
    ext i
    rw [mem_inNeighbors,show i ∈ ({a,b} : Finset V) ↔ i = a ∨ i ∈ {b} from mem_insert,mem_singleton]
    constructor
    · rintro ⟨_,ed⟩
      exact (ed.resolve_left (fun he => he.2 rfl)).1
    intro hi
    have mem : i ∈ B := hi.elim (fun he => he.symm ▸ h.left) (fun he => he.symm ▸ h.right)
    exact ⟨mem_insert_of_mem (mem_insert_of_mem mem),.inr ⟨hi,rfl⟩⟩
  rw [eq,card_pair h.ne]

theorem retain (h : Prescription G S B r x y z e a b t D n C p) (hv : v ∈ B) :
    inNeighbors G S v ⊆ insert y (inNeighbors M T v) := by
  intro i hi
  obtain ⟨hi,ed⟩ := mem_inNeighbors.mp hi
  by_cases eq : i = y
  · exact mem_insert.mpr (.inl eq)
  have old : i ∈ T := by
    by_cases hr : i = r
    · exact mem_insert.mpr (.inl hr)
    apply mem_insert_of_mem
    by_cases hx : i = x
    · exact mem_insert.mpr (.inl hx)
    exact mem_insert_of_mem ((h.source _ (mem_field.mpr ⟨hi,hr,hx⟩) v hv ed).resolve_right eq)
  exact mem_insert_of_mem (mem_inNeighbors.mpr
    ⟨old,.inl ⟨.inl ed,fun he => h.toBlock.noX (he ▸ hv)⟩⟩)

theorem loss (h : Prescription G S B r x y z e a b t D n C p) (hv : v ∈ B) :
    (inNeighbors G S v).card ≤ (inNeighbors M T v).card + 1 :=
  (card_le_card (h.retain hv)).trans (card_insert_le _ _)

theorem merge_reaches (h : Prescription G S B r x y z e a b t D n C p) :
    ∀ i ∈ T, ∃ l, Path M T r i l := by
  have hr : r ∈ T := mem_insert_self _ _
  have hx : x ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have ht : B ⊆ T := fun _ hm => mem_insert_of_mem (mem_insert_of_mem hm)
  obtain ⟨c,hc,len⟩ := h.cycle
  obtain ⟨u,hu,hub⟩ := h.toBlock.hits hc len
  obtain ⟨_,_,path,_⟩ := hc
  have start := (mem_outNeighbors.mp (path.inside u hu)).2
  have reach : ∀ i ∈ B, ∃ l, Path M T r i l := by
    intro i hi
    obtain ⟨l,hl⟩ := h.strongB u hub i hi
    have old : Path M B u i l := hl.change_arcs (by
      intro _ _ j hj _ ed
      exact .inl ⟨.inl ed,fun he => h.toBlock.noX (he ▸ hl.inside j hj)⟩)
    exact ⟨_,(old.mono ht).cons hr
      (.inl ⟨.inl start,fun he => h.toBlock.noX (he ▸ hub)⟩)
      (fun hm => h.toBlock.noR (hl.inside _ hm))⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | hm
  · exact ⟨_,Path.singleton hr⟩
  rcases mem_insert.mp hm with rfl | hb
  · obtain ⟨_,ha⟩ := reach a h.left
    exact ha.reach_snoc hx (.inr ⟨.inl rfl,rfl⟩)
  exact reach _ hb

theorem lift_return (h : Prescription G S B r x y z e a b t D n C p) (hv : v ∈ B)
    (hp : Path M T v r l) :
    ∃ q, Path G S v r q ∧ l.length+1 ≤ q.length ∧
      ∀ i ∈ q, i ∈ B ∨ i ∈ p ∨ i = x ∨ i = r := by
  obtain ⟨_,vr,vx⟩ := mem_field.mp (h.sub hv)
  obtain ⟨u,f,rfl,hf,ur,off⟩ := hp.unsnoc vr
  have ux := h.one u hf.end_in ur
  subst u
  obtain ⟨i,g,rfl,hg,ix,away⟩ := hf.unsnoc vx
  have rel : G i t := by
    rcases (ix.resolve_left (fun he => he.2 rfl)).1 with he | he
    · exact he.symm ▸ h.firstEdge
    exact he.symm ▸ h.secondEdge
  have inside : ∀ w ∈ g, w ∈ B := by
    intro w hw
    have wr : w ≠ r := fun he => off (List.mem_append_left _ (he ▸ hw))
    have wx : w ≠ x := fun he => away (he ▸ hw)
    exact (mem_insert.mp ((mem_insert.mp (hg.inside w hw)).resolve_left wr)).resolve_left wx
  have original : Path G B v i g := {merge_old hg away with inside := inside}
  have dis : List.Disjoint g p := fun w hw hm =>
    (mem_sdiff.mp (h.route.inside w hm)).2 (inside w hw)
  have full := (original.mono h.sub).append (h.route.mono sdiff_subset) rel dis
  refine ⟨_,h.toProfile.finish full h.toProfile.right_parent.2,?_,?_⟩
  · have := h.route.positive
    simp only [List.length_append,List.length_singleton]
    omega
  intro j hj
  simp only [List.mem_append,List.mem_singleton] at hj
  rcases hj with ((hg' | hm) | he) | he
  · exact .inl (inside _ hg')
  · exact .inr (.inl hm)
  · exact .inr (.inr (.inl he))
  exact .inr (.inr (.inr he))

end Prescription
end Jackson.Rooted
