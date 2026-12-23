import Jackson.RootedExact

/-!
# Deleting a vertex that misses x

When the deleted vertex a is a child of the root we redirect its outgoing
arcs to start at the root. This gives one deletion argument both for the
minimum among the root's children and for the minimum away from r,x.
-/

namespace Jackson.Rooted

variable {V : Type*} [DecidableEq V] {G : V → V → Prop} {S : Finset V}
variable {r x a u v : V} {p q : List V} {n C D : ℕ}

def redirect (G : V → V → Prop) (r a : V) : V → V → Prop :=
  fun i j => G i j ∨ (i = r ∧ G r a ∧ G a j)

theorem redirect.loss (v : V) :
    (inNeighbors G S v).card ≤ (inNeighbors (redirect G r a) (S.erase a) v).card + 1 := by
  have sub : inNeighbors G S v ⊆ insert a (inNeighbors (redirect G r a) (S.erase a) v) := by
    intro b hb
    obtain ⟨hb, e⟩ := mem_inNeighbors.mp hb
    by_cases h : b = a
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert_of_mem (mem_inNeighbors.mpr
      ⟨Finset.mem_erase.mpr ⟨h, hb⟩, Or.inl e⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem redirect.lost (hr : r ∈ S) (har : a ≠ r)
    (hlt : (inNeighbors (redirect G r a) (S.erase a) v).card < (inNeighbors G S v).card) :
    G a v ∧ (G r a → G r v) := by
  let T := inNeighbors (redirect G r a) (S.erase a) v
  have sub : (inNeighbors G S v).erase a ⊆ T := by
    intro b hb
    obtain ⟨hne, hb⟩ := Finset.mem_erase.mp hb
    obtain ⟨hb, e⟩ := mem_inNeighbors.mp hb
    exact mem_inNeighbors.mpr ⟨Finset.mem_erase.mpr ⟨hne, hb⟩, Or.inl e⟩
  have mem : a ∈ inNeighbors G S v := by
    by_contra hn
    rw [Finset.erase_eq_of_notMem hn] at sub
    exact not_le_of_gt hlt (Finset.card_le_card sub)
  have e := (mem_inNeighbors.mp mem).2
  refine ⟨e, ?_⟩
  intro era
  by_contra hn
  have hr' : r ∈ T := mem_inNeighbors.mpr
    ⟨Finset.mem_erase.mpr ⟨har.symm, hr⟩, .inr ⟨rfl, era, e⟩⟩
  have hno : r ∉ (inNeighbors G S v).erase a := fun hm =>
    hn (mem_inNeighbors.mp (Finset.mem_erase.mp hm).2).2
  have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hr', sub⟩)
  rw [Finset.card_insert_of_notMem hno, Finset.card_erase_add_one mem] at hle
  exact not_le_of_gt hlt hle

theorem redirect.return_path (hp : Path (redirect G r a) (S.erase a) v r p) :
    Path G (S.erase a) v r p := by
  have hrev : Path (flip G) (S.erase a) r v p.reverse := by
    apply hp.reverse.change_arcs
    intro i _ j _ hne e
    exact e.resolve_right (fun h => hne h.1)
  simpa [flip] using hrev.reverse

theorem redirect.lift (ha : a ∈ S) (hr : r ∈ S) (har : a ≠ r)
    (hp : Path (redirect G r a) (S.erase a) r v p) :
    ∃ q, Path G S r v q ∧ p.length ≤ q.length := by
  by_cases hv : r = v
  · subst v
    rw [hp.same_ends]
    exact ⟨_, Path.singleton hr, le_rfl⟩
  obtain ⟨b, q, rfl, hq, e, hno⟩ := hp.uncons hv
  have hq' : Path G (S.erase a) b v q := by
    refine { hq with chain := hq.chain.imp_of_mem_imp ?_ }
    intro i _ hi _ e
    exact e.resolve_right (fun h => hno (h.1 ▸ hi))
  have hold := hq'.mono (Finset.erase_subset a S)
  rcases e with e | ⟨_, era, eav⟩
  · exact ⟨_, hold.cons hr e hno, le_rfl⟩
  have hna : a ∉ q := fun hm => (Finset.mem_erase.mp (hq.inside a hm)).1 rfl
  have hpath := (hold.cons ha eav hna).cons hr era
    (fun hm => (List.mem_cons.mp hm).elim har.symm hno)
  exact ⟨_, hpath, by simp⟩

omit [DecidableEq V] in
def SafeLoss (G : V → V → Prop) (S : Finset V) (r a : V) (D : ℕ) : Prop :=
  ∀ v ∈ S, G a v → (G r a → G r v) →
    (inNeighbors G S a).card < D ∧ (inNeighbors G S a).card ≤ (inNeighbors G S v).card

/-- In an opposite pair with x, losing a parent at degree four is
impossible. The four-vertex return can be preceded by the lost parent. -/
theorem Minimum.opposite_survives (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (har : a ≠ r) (hne : a ≠ x) (hax : ¬ G a x) (safe : SafeLoss G S r a D)
    (hv : v ∈ S.erase a) (hvr : v ≠ r) (hfour : 4 ≤ (inNeighbors G S v).card) :
    4 ≤ (inNeighbors (redirect G r a) (S.erase a) v).card := by
  by_contra hn
  have hlt : (inNeighbors (redirect G r a) (S.erase a) v).card < (inNeighbors G S v).card :=
    lt_of_lt_of_le (Nat.lt_of_not_ge hn) hfour
  have hle := redirect.loss (S := S) (r := r) (a := a) (G := G) v
  have hvdeg : (inNeighbors G S v).card = 4 := by omega
  obtain ⟨hva, hvs⟩ := Finset.mem_erase.mp hv
  obtain ⟨e, hrv⟩ := redirect.lost h.root har hlt
  obtain ⟨hda, had⟩ := safe v hvs e hrv
  obtain ⟨t, _, _, _, et, hp⟩ := h.four_return hC hvs hvr hvdeg
  have hat : a ≠ t := fun he => hax (he.symm ▸ et)
  have hno : a ∉ [v, t, x, r] := by simp [hva.symm, hat, hne, har]
  have hfloor := h.floor har (hp.cons ha e hno)
  simp only [List.length_cons, List.length_nil] at hfloor
  omega

theorem Minimum.delete_misses (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (har : a ≠ r) (hne : a ≠ x) (hax : ¬ G a x)
    (safe : SafeLoss G S r a D) : False := by
  let H := redirect G r a
  let T := S.erase a
  have hr : r ∈ T := Finset.mem_erase.mpr ⟨har.symm, h.root⟩
  have hx : x ∈ T := Finset.mem_erase.mpr ⟨hne.symm, h.parent⟩
  have sub : T ⊆ S := Finset.erase_subset _ _
  have nar : ¬ G a r := fun e => hne (h.only a ha e)
  have hret : ∀ b, H b r → G b r :=
    fun _ e => e.resolve_right (fun he => nar he.2.2)
  have hback : ¬ H r x := fun e => h.noBack (e.resolve_right (fun he => hax he.2.2))
  have htwo : inNeighbors H T x = inNeighbors G S x := by
    ext b
    simp only [mem_inNeighbors]
    constructor
    · rintro ⟨hb, e⟩
      exact ⟨sub hb, e.resolve_right (fun he => hax he.2.2)⟩
    rintro ⟨hb, e⟩
    exact ⟨Finset.mem_erase.mpr ⟨fun he => hax (he ▸ e), hb⟩, Or.inl e⟩
  have noPair : ∀ b ∈ T, H r b → ¬ H b r := by
    intro b hb e e'
    have he := h.only b (sub hb) (hret b e')
    exact hback (he ▸ e)
  have base : Base H T r x D := by
    refine ⟨hr, hx, h.distinct, Or.inl h.edge, hback,
      fun b hb e => h.only b (sub hb) (hret b e), by rw [htwo, h.two], ?_, ?_, ?_, ?_⟩
    · intro b hb e
      rcases e with e | ⟨he, _, e⟩
      · exact h.noLoop b (sub hb) e
      exact nar (he ▸ e)
    · intro b hb c hc e e'
      have hbr : b ≠ r := by
        rintro rfl
        exact noPair c hc e e'
      have hcr : c ≠ r := by
        rintro rfl
        exact noPair b hb e' e
      have eb := e.resolve_right (fun he => hbr he.1)
      have ec := e'.resolve_right (fun he => hcr he.1)
      rcases h.opposite b (sub hb) c (sub hc) eb ec with ⟨he, h4⟩ | ⟨he, h4⟩
      · exact .inl ⟨he, h.opposite_survives hC ha har hne hax safe hc hcr h4⟩
      · exact .inr ⟨he, h.opposite_survives hC ha har hne hax safe hb hbr h4⟩
    · intro v p hvr hp
      have hold := redirect.return_path hp
      have hf := h.floor hvr (hold.mono sub)
      by_cases hlt : (inNeighbors H T v).card < (inNeighbors G S v).card
      · obtain ⟨e, hrv⟩ := redirect.lost h.root har hlt
        obtain ⟨hda, had⟩ := safe v (sub hp.start_in) e hrv
        have hno : a ∉ p := fun hm => (Finset.mem_erase.mp (hp.inside a hm)).1 rfl
        have hlong := h.floor har ((hold.mono sub).cons ha e hno)
        rw [List.length_cons] at hlong
        have hloss : (inNeighbors G S v).card ≤ (inNeighbors H T v).card + 1 := redirect.loss _
        omega
      exact hf.trans (le_of_not_gt hlt)
    · intro v hv
      obtain ⟨p, hp⟩ := h.access hC ha har hv
      exact ⟨p, hp.change_arcs (fun _ _ _ _ _ e => Or.inl e)⟩
  have hsub : ancestors H T r ⊆ T := fun _ h => (mem_ancestors.mp h).1
  have hc : Counter H (ancestors H T r) r x D n C := by
    refine ⟨base.trim, h.lower, h.upper, ?_⟩
    intro v p hp
    obtain ⟨q, hq, hlen⟩ := redirect.lift ha h.root har (hp.mono hsub)
    exact (Nat.add_le_add_right (Nat.add_le_add_right hlen C) 40).trans (h.short hq)
  exact not_le_of_gt (Finset.card_erase_lt_of_mem ha)
    ((h.order hc).trans (Finset.card_le_card hsub))

theorem Minimum.least_sends (h : Minimum G S r x D n C) (hC : 100 ≤ C)
    (ha : a ∈ S) (har : a ≠ r) (hne : a ≠ x)
    (low : (inNeighbors G S a).card < D)
    (least : ∀ v ∈ S, v ≠ r → v ≠ x →
      (inNeighbors G S a).card ≤ (inNeighbors G S v).card) : G a x := by
  by_contra hn
  apply h.delete_misses hC ha har hne hn
  intro v hv e _
  have hvr : v ≠ r := fun he => hne (h.only a ha (he ▸ e))
  have hvx : v ≠ x := fun he => hn (he ▸ e)
  exact ⟨low, least v hv hvr hvx⟩

end Jackson.Rooted
