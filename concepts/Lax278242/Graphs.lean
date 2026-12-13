import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Log

/-!
---
title: Connected blocking partitions
type: definition
---
A partition assigns each vertex its entire part. Any two vertices of a part
must be connected inside it. Connectivity is expressed by propagation of
arbitrary predicates along edges of the induced graph. A walk is clean if
its vertices belong to pairwise distinct parts, so it is automatically a path.
To be $b$-blocking it suffices to exclude a clean walk of length $b+1$, since
each longer clean walk has such a prefix. Width counts vertices.
-/

namespace Lax278242.Graphs

variable {V : Type} (G : SimpleGraph V)

/-- Reachability inside an induced subgraph. -/
def Link (A : Set V) (x y : V) : Prop :=
  x ∈ A ∧ y ∈ A ∧ ∀ P : V → Prop, P x →
    (∀ u ∈ A, ∀ v ∈ A, G.Adj u v → P u → P v) → P y

def ConnectedIn (A : Set V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Link G A x y

def Parts (A : Set V) (p : V → Set V) (w : ℕ) : Prop :=
  ∀ x ∈ A, x ∈ p x ∧ p x ⊆ A ∧ (p x).ncard ≤ w ∧
    ConnectedIn G (p x) ∧ ∀ y ∈ p x, p y = p x

def Steps (v : ℕ → V) (l u : ℕ) : Prop :=
  ∀ i, l ≤ i → i < u → G.Adj (v i) (v (i+1))

def Inside (A : Set V) (v : ℕ → V) (l u : ℕ) : Prop :=
  ∀ i, l ≤ i → i ≤ u → v i ∈ A

def Clean (p : V → Set V) (v : ℕ → V) (l u : ℕ) : Prop :=
  ∀ i j, l ≤ i → i < j → j ≤ u → p (v i) ≠ p (v j)

def Blocking (A : Set V) (p : V → Set V) (b : ℕ) : Prop :=
  ∀ v : ℕ → V, ∀ l u, Steps G v l u → Inside A v l u → Clean p v l u → u ≤ l + b

def HasBlocking (b w : ℕ) : Prop :=
  ∃ p : V → Set V, Parts G Set.univ p w ∧ Blocking G Set.univ p b

def DegreeAtMost (D : ℕ) : Prop :=
  ∀ x, {y | G.Adj x y}.ncard ≤ D

/-- A natural-valued layer coordinate. -/
def Layering (f : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → f x ≤ f y + 1

end Lax278242.Graphs
