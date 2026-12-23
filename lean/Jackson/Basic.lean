import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! Directed paths and cycles. All lengths in this development count vertices. -/
namespace Jackson

variable {V : Type*}

def Oriented (G : V → V → Prop) : Prop := ∀ ⦃x y⦄, G x y → ¬ G y x

open scoped Classical in
noncomputable def outNeighbors (G : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter (G x)

noncomputable def inNeighbors (G : V → V → Prop) (S : Finset V) (x : V) :=
  outNeighbors (flip G) S x

structure Path (G : V → V → Prop) (S : Finset V) (x y : V) (p : List V) : Prop where
  nodup : p.Nodup
  chain : p.IsChain G
  inside : ∀ v ∈ p, v ∈ S
  first : p.head? = some x
  last : p.getLast? = some y

def Strong (G : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ p, Path G S x y p

def Cycle (G : V → V → Prop) (S : Finset V) (p : List V) : Prop :=
  ∃ x y, Path G S x y p ∧ G y x

variable {G : V → V → Prop} {S T : Finset V} {x y z w : V} {p q : List V}

open scoped Classical

@[simp] theorem mem_outNeighbors : y ∈ outNeighbors G S x ↔ y ∈ S ∧ G x y :=
  Finset.mem_filter

@[simp] theorem mem_inNeighbors : y ∈ inNeighbors G S x ↔ y ∈ S ∧ G y x :=
  Finset.mem_filter

theorem Path.singleton (hx : x ∈ S) : Path G S x x [x] :=
  ⟨by simp, .singleton _, by simpa using hx, rfl, rfl⟩

theorem Path.mono (hp : Path G S x y p) (h : S ⊆ T) : Path G T x y p :=
  { hp with inside := fun v hv => h (hp.inside v hv) }

theorem Path.ne_nil (hp : Path G S x y p) : p ≠ [] := by
  intro he
  have := hp.first
  simp [he] at this

theorem Path.start_mem (hp : Path G S x y p) : x ∈ p :=
  List.mem_of_mem_head? (by simp [hp.first])

theorem Path.end_mem (hp : Path G S x y p) : y ∈ p :=
  List.mem_of_mem_getLast? (by simp [hp.last])

theorem Path.append (hp : Path G S x y p) (hq : Path G S z w q)
    (e : G y z) (dis : List.Disjoint p q) : Path G S x w (p ++ q) where
  nodup := List.nodup_append.mpr ⟨hp.nodup, hq.nodup, fun a ha b hb he => dis ha (he ▸ hb)⟩
  chain := hp.chain.append hq.chain (by simpa [hp.last, hq.first] using e)
  inside v hv := (List.mem_append.mp hv).elim (hp.inside v) (hq.inside v)
  first := by simp [List.head?_append, hp.first]
  last := by simp [List.getLast?_append, hq.last]

theorem Path.snoc (hp : Path G S x y p) (hz : z ∈ S) (e : G y z) (fresh : z ∉ p) :
    Path G S x z (p ++ [z]) :=
  hp.append (.singleton hz) e (by simpa using fresh)

theorem Path.cons (hp : Path G S x y p) (hz : z ∈ S) (e : G z x) (fresh : z ∉ p) :
    Path G S z y (z :: p) :=
  (Path.singleton hz).append hp e (by simpa using fresh)

theorem Path.reverse (hp : Path G S x y p) : Path (flip G) S y x p.reverse where
  nodup := List.nodup_reverse.mpr hp.nodup
  chain := List.isChain_reverse.mpr hp.chain
  inside v hv := hp.inside v (List.mem_reverse.mp hv)
  first := by simpa using hp.last
  last := by simpa using hp.first

end Jackson
