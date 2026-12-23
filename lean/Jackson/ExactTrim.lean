import Jackson.ExactInitial

/-! A choice of the pruning parameter for any requested accuracy.
The case c = 0 discards the singletons. In the other case the retained
singleton set has order at least d/(2c). -/
namespace Jackson.Pruning
open Finset
universe u

def Result {V : Type*} [DecidableEq V] (G : V → V → Prop) (S : Finset V) (d m c : ℕ) : Prop :=
  ∃ E, m*E ≤ d ∧ ∃ K ⊆ S, ∃ H B s, DegreeGroups G K H B s d E ∧
    ((c = 0 ∧ H = B) ∨ (0 < c ∧ d ≤ 2*c*(H \ B).card))

theorem trim_accuracy (m c : ℕ) :
    ∃ n : ℕ, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {S : Finset V} {d w : ℕ}, Raw G S d n w →
      (if c = 0 then n*w ≤ d else d ≤ c*w) → Result G S d m c := by
  obtain ⟨a,ma,ca,ah⟩ : ∃ a : ℕ, 80*m ≤ a ∧ c*10^18 ≤ a ∧ 10^18 ≤ a :=
    ⟨80*m+c*10^18+10^18,by omega,by omega,by omega⟩
  let n := 128*a*a
  have ha : 1 ≤ a := by omega
  have na : a ≤ n := by
    have := Nat.mul_le_mul_left (128*a) ha
    unfold n
    omega
  refine ⟨n,?_⟩
  rintro V dec G S d w ⟨big,K,H,B,s,k,E,h,small,rfl⟩ alt
  let t := d/a
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have atd : a*t ≤ d := Nat.mul_div_le _ _
  have bound : d ≤ 2*a*t := by
    have step := Nat.mod_add_div d a
    have rem := Nat.mod_lt d ha
    have lo := Nat.mul_le_mul_left a ht
    rw [Nat.mul_assoc]
    change d % a + a*t = d at step
    omega
  have test : ∀ z, n*z ≤ d → 128*a*z ≤ t := by
    intro z hz
    exact (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_right_comm]; exact hz)
  have e := test E small
  have et : E ≤ t := by
    have := Nat.mul_le_mul_right E (show 1 ≤ 128*a by omega)
    omega
  have scale : 10^18*t ≤ d := (Nat.mul_le_mul_right t
    ah).trans atd
  have goal : m*(2*(40*t)) ≤ d := by
    rw [show m*(2*(40*t)) = (80*m)*t by ring]
    exact (Nat.mul_le_mul_right t ma).trans atd
  have dd := h.low
  have top := h.high
  have price : 8*k ≤ 32*a*t := by
    rw [Nat.mul_assoc] at bound ⊢
    omega
  have quad : ∀ z, 32*a*z ≤ t → 8*k*z ≤ t*t := by
    intro z hz
    apply (Nat.mul_le_mul_right z price).trans
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right t hz
  split at alt
  next hc =>
    have w := test _ alt
    have fit : 32*a*(E+2*(H \ B).card) ≤ t := by
      rw [show 32*a*(E+2*(H \ B).card) = 32*a*E+64*a*(H \ B).card by ring]
      rw [Nat.mul_assoc] at e w
      rw [Nat.mul_assoc,Nat.mul_assoc 64]
      omega
    have := Nat.mul_le_mul_right (E+2*(H \ B).card) (by omega : 1 ≤ 32*a)
    have := quad _ fit
    rw [Nat.mul_assoc] at this
    obtain ⟨U,us,H',B',st,eq⟩ := prune_small_size h.base h.floor h.cap h.size ht
      (by omega) (by omega) (by omega)
    exact ⟨_,goal,U,us.trans h.sub,H',B',s,st.exactGroups dd (by omega),.inl ⟨hc,eq⟩⟩
  next hc =>
    have wide : 10^18*t ≤ (H \ B).card := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hc)
      rw [← Nat.mul_assoc]
      exact ((Nat.mul_le_mul_right t ca).trans atd).trans alt
    have fit : 32*a*E ≤ t := (Nat.mul_le_mul_right E (by omega : 32*a ≤ 128*a)).trans e
    obtain ⟨U,us,H',B',st,left⟩ := prune_mixed_size h.base h.orient h.floor h.cap h.size ht
      et (quad E fit) wide
    refine ⟨_,goal,U,us.trans h.sub,H',B',s,st.exactGroups dd (by omega),
      .inr ⟨Nat.pos_of_ne_zero hc,?_⟩⟩
    rw [show 2*c*(H' \ B').card = c*(2*(H' \ B').card) by ring]
    exact alt.trans (Nat.mul_le_mul_left c (by omega))

end Jackson.Pruning
