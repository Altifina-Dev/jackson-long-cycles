import Jackson.ExactGroups
import Jackson.ExactPacking

/-! The limiting quantifiers in Sections 4 and 6. The estimates hold
uniformly over the graph, deletion set, roots, and current packing. -/
namespace Jackson
open Finset Pruning Packing
universe u

variable {d e f : ℕ → ℕ}

theorem Grows.constant (grow : Grows d) (k : ℕ) : Sublinear d (fun _ => k) :=
  fun n => grow (n*k)

theorem Sublinear.add (h : Sublinear d e) (g : Sublinear d f) :
    Sublinear d (fun i => e i + f i) := by
  intro n
  obtain ⟨a,p⟩ := h (2*n)
  obtain ⟨b,q⟩ := g (2*n)
  refine ⟨a+b,fun i hi => ?_⟩
  have pp := p i (by omega)
  have qq := q i (by omega)
  rw [Nat.mul_add]
  rw [Nat.mul_assoc] at pp qq
  omega

theorem Sublinear.tests (h : Sublinear d e) (c : ℕ) :
    ∃ N, ∀ i ≥ N, 10^18*e i ≤ d i ∧
      ∀ w : ℕ, d i ≤ c*w → 10^18*e i ≤ w := by
  obtain ⟨N,p⟩ := h ((c+1)*10^18)
  refine ⟨N,fun i hi => ?_⟩
  have := p i hi
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at this
  refine ⟨by omega,fun w hw => ?_⟩
  by_contra! lt
  have := Nat.mul_le_mul_left c (Nat.le_of_lt lt)
  omega

/-- Linear many distinct parent groups, with an explicit positive
fraction depending only on the singleton lower bound. -/
private theorem quota (c d : ℕ) (large : 4*(c+1) ≤ d) :
    ∃ t, d ≤ 8*(c+1)*t ∧ 4*t ≤ d ∧ ∀ w : ℕ, d ≤ c*w → 4*t ≤ w := by
  let t := d/(4*(c+1))
  have pos : 1 ≤ 4*(c+1) := by omega
  have tp : 1 ≤ t := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have rem := Nat.mod_lt d pos
  have eq : d%(4*(c+1)) + 4*(c+1)*t = d := Nat.mod_add_div _ _
  have := Nat.mul_le_mul_left (4*(c+1)) tp
  have lim : c*(4*t)+4*t = 4*(c+1)*t := by ring
  refine ⟨t,?_,by omega,?_⟩
  · rw [show 8*(c+1)*t = 2*(4*(c+1)*t) by ring]
    omega
  intro w hw
  by_contra! lt
  have := Nat.mul_le_mul_left c (Nat.le_of_lt lt)
  omega

/-- Proposition 15, after any sublinear number of group deletions. -/
theorem proposition15_eventually (large : Grows d) (small : Sublinear d e)
    (loss : Sublinear d f) (c : ℕ) :
    ∃ N, ∀ i ≥ N, ∃ t, d i ≤ 8*(c+1)*t ∧
      ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
        {K H B : Finset V} {s l : V → V}, Oriented G →
        DegreeGroups G K H B s (d i) (e i) → (H ≠ B → d i ≤ c*(H \ B).card) →
        Labels G K H B s l → ∀ R : Finset V, R.card ≤ f i →
        GroupPaths G (kept H B R s) (H \ R) (B \ R) s l t := by
  obtain ⟨a,p⟩ := ((small.add loss).add (large.constant 1)).tests c
  obtain ⟨b,q⟩ := large (4*(c+1))
  refine ⟨a+b,fun i hi => ?_⟩
  obtain ⟨big,wide⟩ := p i (by omega)
  obtain ⟨t,frac,td,tw⟩ := quota c (d i) (q i (by omega))
  refine ⟨t,frac,?_⟩
  intro V dec G K H B s l ho g lin lab R hr
  exact proposition15_paths g ho lab R (by omega)
    (fun ne => by have := wide _ (lin ne); omega) t td (fun ne => tw _ (lin ne))

/-- Proposition 18 with the four independent small parameters. -/
theorem proposition18_eventually {M L : ℕ → ℕ} (large : Grows d) (small : Sublinear d e)
    (few : Sublinear d f) (cost : Sublinear d M) (short : Sublinear d L) (c : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {S K H B X : Finset V} {s : V → V} {a b : V},
      Oriented G → Strong G S → Roots G S (d i) a b → 1 ≤ M i →
      (∀ v ∈ S, d i+1 ≤ (outNeighbors G S v).card + M i) → K ⊆ S →
      DegreeGroups G K H B s (d i) (e i) → (H ≠ B → d i ≤ c*(H \ B).card) →
      X.card ≤ f i → (∀ p, Cycle G (S \ (K ∪ X)) p → p.length ≤ L i) →
      ∃ p, Cycle G S p ∧ 2*d i+1 ≤ p.length + M i := by
  obtain ⟨N,p⟩ := ((((small.add few).add short).add cost).add (large.constant 10)).tests c
  refine ⟨N,?_⟩
  intro i hi V dec G S K H B X s a b ho hs roots pos deg sub h lin hx cycles
  obtain ⟨big,wide⟩ := p i hi
  exact proposition18 ho hs roots pos deg sub h cycles (by omega)
    (fun ne => by have := wide _ (lin ne); omega)

/-- Lemma 19 needs only the trimmed groups, the full degrees on K
and the two root bounds, with the original start set fixed. -/
theorem lemma19_eventually (large : Grows d) (small : Sublinear d e) (c : ℕ) :
    ∃ N, ∀ i ≥ N, ∀ {V : Type u} [DecidableEq V] {G : V → V → Prop}
      {S K H B U : Finset V} {s f : V → V} {a b : V} {M : ℕ},
      Oriented G → Strong G S → Roots G S (d i) a b → 1 ≤ M →
      (∀ v ∈ S, d i+1 ≤ (outNeighbors G S v).card + M) →
      DegreeGroups G K H B s (d i) (e i) → (H ≠ B → d i ≤ c*(H \ B).card) →
      (∀ v ∈ K, d i ≤ (outNeighbors G S v).card) →
      K ⊆ U → U ⊆ S → Valid G H U f → U.card + M ≤ 2*d i →
      ∃ z ∈ S \ U, ∃ q, Valid G H (insert z U) q ∧ ∃ P, Rows G H (insert z U) q P := by
  obtain ⟨N,p⟩ := (small.add (large.constant 1)).tests c
  refine ⟨N,?_⟩
  intro i hi V dec G S K H B U s f a b M ho hs roots pos deg h lin full
  obtain ⟨big,wide⟩ := p i hi
  exact lemma19 ho hs roots pos deg h full big (fun ne => wide _ (lin ne))

end Jackson
