import Lax790473.Graphs

/-!
---
title: Balanced separations and detached levels
type: theorem
---
Assume that in each induced subgraph any sufficiently large set of marked
vertices admits a separation of order at most $k$ with at most two thirds
of the marks strictly on either side. For maximum degree at most $\Delta$,
a detached depth function exists. Within any connected set at depths at least
$b$, at most $90 k\Delta(15\Delta)^t$ vertices have depth at most $b+t$.
A vertex's neighbours one level up towards the root are connected inside
that level. These are the consequences of the detached tree-partition lemma
of Distel, Hickingbotham, Seweryn and Wood that we use.
-/

namespace Lax790473.Separators
open Lax790473.Graphs
variable {V : Type} (G : SimpleGraph V)

def Sides (A L R : Set V) : Prop :=
  L ∪ R = A ∧ ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
    (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)

def Balanced (U : Set V) (k : ℕ) : Prop :=
  ∀ A ⊆ U, ∀ S ⊆ A, 15*k ≤ S.ncard →
    ∃ L R, Sides G A L R ∧ (L ∩ R).ncard ≤ k ∧
      3 * (S \ L).ncard ≤ 2 * S.ncard ∧ 3 * (S \ R).ncard ≤ 2 * S.ncard

def Levels (A : Set V) (d : V → ℕ) (w D : ℕ) : Prop :=
  (∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → d x ≤ d y + 1) ∧
  (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z →
    d x = d y + 1 → d x = d z + 1 →
    Link G {v | v ∈ A ∧ d v = d y} y z) ∧
  ∀ C ⊆ A, ConnectedIn G C → ∀ b : ℕ, (∀ x ∈ C, b ≤ d x) →
    ∀ t : ℕ, {x | x ∈ C ∧ d x ≤ b+t}.ncard ≤ w * D^t

axiom detached {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V}
    {k Δ : ℕ} (hk : 0 < k) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (sep : Balanced G U k) :
    ∃ d : V → ℕ, Levels G U d (90*k*Δ) (15*Δ)

end Lax790473.Separators
