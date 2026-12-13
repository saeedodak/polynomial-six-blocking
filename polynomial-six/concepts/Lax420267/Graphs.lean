import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

/-!
---
title: Connected blocking partitions
type: definition
---
A partition of a finite simple graph is *connected* if each part induces
a connected subgraph. Its width is the largest part size, with width zero
for the empty partition. A path is *clean* if the parts of its vertices
are pairwise distinct, including the two endpoints. A connected partition
is $b$-blocking if every clean path has at most $b$ edges.

Here $p(x)$ is the entire part of $x$. Reachability inside a set is expressed
by propagation of predicates along its edges. A clean walk cannot repeat a
vertex, so bounding the length of clean walks also gives the path condition.
The degree bound counts distinct neighbours. A layering assigns natural
numbers to vertices with adjacent values differing by at most one.
-/

namespace Lax420267.Graphs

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

end Lax420267.Graphs
