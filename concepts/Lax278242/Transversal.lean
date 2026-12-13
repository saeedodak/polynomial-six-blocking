import Lax278242.Separators

/-!
---
title: Intersecting connected sets and balanced separations
type: theorem
---
If each pairwise intersecting family of nonempty connected vertex sets can
be hit by at most $k$ vertices, there are balanced separations of order at most $k$.
We also use a layered version where at most $k$ vertices are taken per layer.
-/

namespace Lax278242.Transversal
open Lax278242.Graphs Lax278242.Separators
variable {V : Type} (G : SimpleGraph V)

def Family (A : Set V) (F : Set (Set V)) : Prop :=
  (∀ X ∈ F, X ⊆ A ∧ ConnectedIn G X) ∧ ∀ X ∈ F, ∀ Y ∈ F, (X ∩ Y).Nonempty

def Thin (A : Set V) (k : ℕ) : Prop :=
  ∀ F, Family G A F → ∃ T : Set V, T ⊆ A ∧ T.ncard ≤ k ∧ ∀ X ∈ F, (X ∩ T).Nonempty

def Layered (f : V → ℕ) (k : ℕ) : Prop :=
  Layering G f ∧ ∀ F, Family G Set.univ F → ∃ T : Set V,
    (∀ i, {x | x ∈ T ∧ f x = i}.ncard ≤ k) ∧ ∀ X ∈ F, (X ∩ T).Nonempty

axiom balanced {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V} {k : ℕ}
    (thin : Thin G U k) : Balanced G U k

end Lax278242.Transversal
