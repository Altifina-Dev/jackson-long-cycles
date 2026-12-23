import Jackson.Core
import Jackson.Entrance

/-!
# Testing a smaller region (§2.4)

An outside parent on the entrance path pays for its entire prefix. We
charge only the number of lost parents. If the last sender is in the
contact group, a return from the second entrance bounds the internal
path by closing a cycle. Otherwise the same return lengthens a path.
-/
namespace Jackson

variable {V : Type*} {G : V → V → Prop} {W S T J K : Finset V}
  {α cost : V → ℕ} {u v x y z g b : V} {d A C M f L : ℕ} {p q l B : List V}

theorem Entrance.follow (hp : Entrance G J K x g p) (sub : K ⊆ J)
    (hl : Path G K g b l) :
    ∃ r, Path G J x b r ∧ p.length + l.length = r.length + 1 ∧
      ∀ a ∈ r, a ∈ p ∨ a ∈ K := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hl.first
  have hd : List.Disjoint p t := by
    intro w hw ht
    have e := hp.only w hw (hl.inside w (.tail _ ht))
    exact (List.nodup_cons.mp hl.nodup).1 (e ▸ ht)
  refine ⟨_, hp.toPath.continueTo (hl.mono sub) hd, by simp; omega, ?_⟩
  intro a ha
  exact (List.mem_append.mp ha).imp_right fun h => hl.inside a (.tail _ h)

variable [DecidableEq V]

theorem Access.approach (a : Access G S J u y d M)
    (sub : K ⊆ J) (e : Entrance G (insert y J) K y g p)
    (hl : Path G K g b l) (hlen : f ≤ l.length) (he : f + L = 2*d) :
    M + p.length ≤ L := by
  obtain ⟨r, hr, hlen', _⟩ := e.follow (sub.trans (Finset.subset_insert _ _)) hl
  have := a.bound hr
  omega

/-- B includes the optional extra vertex in the first contact group.
The second departure runs to g, in a different group. -/
structure ReturnData (G : V → V → Prop) (S J K T : Finset V)
    (y v g b : V) (B q : List V) (M f L : ℕ) : Prop where
  region : Strong G T
  target : v ∈ T
  sub : T ⊆ J
  base : K ⊆ J
  approach : Path G (insert y J) y b B
  ordered : B.Pairwise (fun i j => i ∈ K → j ∈ K)
  short : M + B.length ≤ L+1
  apart : ∀ a ∈ T, a ∉ K ∧ a ∉ B
  parents : ∀ a ∈ S, ∀ z ∈ T, G a z → a ∈ T ∨ a ∈ B
  departure : Entrance G J K v g (v :: q)
  clear : ∀ a ∈ q, a ∉ T ∧ a ∉ B
  long : ∀ a ∈ B, a ∈ K → ∃ l, Path G K g a l ∧ f ≤ l.length
  last : b ∈ K

variable (R : ReturnData G S J K T y v g b B q M f L)

include R in
theorem ReturnData.extend (hp : Path G T z v p) (hl : Path G K g x l) (hlen : f ≤ l.length) :
    ∃ r, Path G J z x r ∧ p.length + f ≤ r.length ∧ ∀ a ∈ r, a ∈ B → a ∈ K := by
  have hd : List.Disjoint p q := fun a ha hq => (R.clear a hq).1 (hp.inside a ha)
  have he : Entrance G J K z g (p ++ q) := by
    refine ⟨(hp.mono R.sub).continueTo R.departure.toPath hd, R.departure.target, ?_⟩
    intro w hw hk
    rcases List.mem_append.mp hw with hm | hm
    · exact False.elim ((R.apart w (hp.inside w hm)).1 hk)
    · exact R.departure.only w (.tail _ hm) hk
  obtain ⟨r,hr,hsize,hmem⟩ := he.follow R.base hl
  have hq : q ≠ [] := by
    intro eq
    have hlast := R.departure.last
    simp [eq] at hlast
    exact (R.apart v R.target).1 (hlast.symm ▸ R.departure.target)
  refine ⟨r,hr,?_,?_⟩
  · have := List.length_pos_iff.mpr hq
    rw [List.length_append] at hsize
    omega
  · intro a ha hb
    exact (hmem a ha).resolve_left fun h => (List.mem_append.mp h).elim
      (fun hm => (R.apart a (hp.inside a hm)).2 hb) (fun hm => (R.clear a hm).2 hb)

noncomputable def lost (G : V → V → Prop) (S T : Finset V) (z : V) :=
  inNeighbors G (S \ T) z

include R in
theorem ReturnData.prefix (hz : z ∈ T) (has : (lost G S T z).Nonempty) :
    ∃ x l, Path G (insert y J) y x l ∧ G x z ∧
      (lost G S T z).card ≤ l.length ∧ l.length ≤ B.length ∧
      (∀ a ∈ l, a ∈ B) ∧ (∀ a ∈ l, a ∈ K → x ∈ K) := by
  have cover : ∀ a ∈ lost G S T z, a ∈ B := by
    intro a ha
    obtain ⟨hs,e⟩ := mem_inNeighbors.mp ha
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hs
    exact (R.parents a hs z hz e).resolve_left hn
  obtain ⟨a,ha⟩ := has
  obtain ⟨s,w,t,he,hw,ht⟩ := last_contact (fun x => x ∈ lost G S T z) ⟨a,cover a ha,ha⟩
  have hap := R.approach
  rw [he] at hap
  refine ⟨w, s ++ [w], hap.through, (mem_inNeighbors.mp hw).2, ?_, ?_, ?_, ?_⟩
  · apply le_trans _ (List.toFinset_card_le _)
    apply Finset.card_le_card
    intro v hv
    have h := cover v hv
    rw [he, show s ++ w :: t = (s ++ [w]) ++ t by simp] at h
    exact List.mem_toFinset.mpr ((List.mem_append.mp h).resolve_right (fun hm => ht v hm hv))
  · simp [he]
  · intro v hv
    rw [he, show s ++ w :: t = (s ++ [w]) ++ t by simp]
    exact List.mem_append_left _ hv
  · intro v hv hk
    have ho := R.ordered
    rw [he] at ho
    rcases List.mem_append.mp hv with h | h
    · exact (List.pairwise_append.mp ho).2.2 v h w (.head _) hk
    · exact List.mem_singleton.mp h ▸ hk

end Jackson
