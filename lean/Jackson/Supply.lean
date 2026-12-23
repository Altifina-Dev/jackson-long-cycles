import Jackson.Density

/-! The auxiliary link supply from minimum degrees, before choosing
the unused paths or an order for their insertion. -/
namespace Jackson.Joining
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] {G : V → V → Prop}
    {B L R X T : Finset V} {e t : ℕ}

private theorem remaining (big : B.card ≤ 2*L.card + 2*e)
    (tiny : 100*(T.card+e) ≤ B.card) : 49*B.card ≤ 100*(L \ T).card := by
  have := card_sdiff_add_card_inter L T
  have := card_le_card (show L ∩ T ⊆ T from inter_subset_right)
  omega

theorem Dense.supply (h : Dense G B e)
    (margin : 100*(4*(4*256*t + X.card) + e) ≤ B.card)
    (enough : 2*e+1 ≤ t) (tests : B.card * B.card ≤ 2^t)
    (extra : ∀ x ∈ X, 4*(4*256*t + X.card) + 2 ≤ (inNeighbors G B x).card ∧
      4*(4*256*t + X.card) + 2 ≤ (outNeighbors G B x).card) : Supply G B X := by
  have hn : 0 < B.card := by omega
  have small : 100*e ≤ B.card := by omega
  apply supply_of_counts (card_pos.mp hn) (by decide : 0 < 256) tests enough
  · intro T ht u hu v hv
    have tiny : 100*(T.card+e) ≤ B.card := by omega
    let L := inNeighbors G B u \ T
    let R := outNeighbors G B v \ T
    have ls : L ⊆ B := fun _ hz => (mem_inNeighbors.mp (mem_sdiff.mp hz).1).1
    have rs : R ⊆ B := fun _ hz => (mem_outNeighbors.mp (mem_sdiff.mp hz).1).1
    have bound := h.across ls rs small (remaining (h.inc u hu) tiny) (remaining (h.out v hv) tiny)
    apply bound.trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp
    obtain ⟨prod,e⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp prod
    obtain ⟨left,hl⟩ := mem_sdiff.mp l
    obtain ⟨right,hr⟩ := mem_sdiff.mp r
    obtain ⟨hb,toU⟩ := mem_inNeighbors.mp left
    obtain ⟨hc,fromV⟩ := mem_outNeighbors.mp right
    have ne : p.1 ≠ p.2 := fun he => h.loopless _ hb (by rw [he]; rw [he] at e; exact e)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hb,hl⟩,
      mem_sdiff.mpr ⟨hc,hr⟩⟩,ne,e⟩,toU,fromV⟩
  · intro u hu
    exact (h.few_missing _ hu).trans (Nat.le_succ _)
  · intro x hx T ht
    obtain ⟨hi,ho⟩ := extra x hx
    obtain ⟨a,ha,an⟩ := not_subset.mp (show ¬ inNeighbors G B x ⊆ T from
      fun sub => by have := card_le_card sub; omega)
    obtain ⟨b,hb,bn⟩ := not_subset.mp (show ¬ outNeighbors G B x ⊆ insert a T from
      fun sub => by have := card_le_card sub; have := card_insert_le a T; omega)
    obtain ⟨ha,ax⟩ := mem_inNeighbors.mp ha
    obtain ⟨hb,xb⟩ := mem_outNeighbors.mp hb
    exact ⟨a,mem_sdiff.mpr ⟨ha,an⟩,b,mem_sdiff.mpr ⟨hb,fun h => bn (mem_insert_of_mem h)⟩,
      fun he => bn (mem_insert.mpr (.inl he.symm)),ax,xb⟩
  · intro u hu v hv T ht
    have tiny : 100*(T.card+e) ≤ B.card := by omega
    let L := outNeighbors G B u \ T
    let R := inNeighbors G B v \ T
    have ls : L ⊆ B := fun _ hz => (mem_outNeighbors.mp (mem_sdiff.mp hz).1).1
    have rs : R ⊆ B := fun _ hz => (mem_inNeighbors.mp (mem_sdiff.mp hz).1).1
    have bound := h.across ls rs small (remaining (h.out u hu) tiny) (remaining (h.inc v hv) tiny)
    have pos : 0 < links G L R := by have := Nat.mul_pos hn hn; omega
    obtain ⟨⟨a,b⟩,hp⟩ := card_pos.mp pos
    obtain ⟨prod,edge⟩ := mem_filter.mp hp
    obtain ⟨l,r⟩ := mem_product.mp prod
    have ua : G u a := (mem_outNeighbors.mp (mem_sdiff.mp l).1).2
    have bv : G b v := (mem_inNeighbors.mp (mem_sdiff.mp r).1).2
    have ab : G a b := edge
    exact ⟨a,mem_sdiff.mpr ⟨ls l,(mem_sdiff.mp l).2⟩,
      b,mem_sdiff.mpr ⟨rs r,(mem_sdiff.mp r).2⟩,fun he => h.loopless _ (ls l)
        (by rwa [← he] at ab),ua,ab,bv⟩

end Jackson.Joining
