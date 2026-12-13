import Lax420267.Graphs

/-!
---
title: Planarity via finite sphere triangulations
type: definition
---
A graph is planar in the following combinatorial sense if it embeds as a
subgraph of the one-skeleton of a finite sphere triangulation. The vertex map
is injective and preserves adjacency. Extra vertices and edges are allowed.

The triangulation has distinct two-vertex edges and distinct triangular faces.
All sides are edges and each edge lies in two faces. At each vertex the incident
faces are nonempty and stay connected through incident edges after omitting
any one such edge. The one-skeleton is connected and $|V|-|E|+|F|=2$.
Equivalence with a crossing-free Euclidean drawing is outside the result.
-/

namespace Lax420267.Sphere

open Lax420267.Graphs

variable {W E F : Type}

/-- Adjacency from the permitted indices in a family of unordered edges. -/
def graph (edge : E → Set W) (allowed : Set E) : SimpleGraph W where
  Adj x y := x ≠ y ∧ ∃ e ∈ allowed, x ∈ edge e ∧ y ∈ edge e
  symm := ⟨by
    rintro x y ⟨n,e,a,b,c⟩
    exact ⟨Ne.symm n,e,a,c,b⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def dual (edge : E → Set W) (face : F → Set W) (e : E) :=
  {i | edge e ⊆ face i}

def star (face : F → Set W) (x : W) := {i | x ∈ face i}

structure Triangulation (W E F : Type) [Finite W] [Finite E] [Finite F] where
  edge : E → Set W
  face : F → Set W
  distinctEdges : Function.Injective edge
  distinctFaces : Function.Injective face
  vertex : Nonempty W
  pairs : ∀ e, (edge e).ncard = 2
  triples : ∀ i, (face i).ncard = 3
  sides : ∀ i x y, x ∈ face i → y ∈ face i → x ≠ y → ∃ e, edge e = {x,y}
  two : ∀ e, (dual edge face e).ncard = 2
  incident : ∀ x, (star face x).Nonempty
  around : ∀ x (omitEdge : Set E), omitEdge.ncard ≤ 1 →
    ConnectedIn (graph (dual edge face) {e | x ∈ edge e ∧ e ∉ omitEdge}) (star face x)
  connected : ConnectedIn (graph edge Set.univ) Set.univ
  euler : Nat.card E + 2 = Nat.card W + Nat.card F

def Planar {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W E F : Type) (_ : Finite W) (_ : Finite E) (_ : Finite F)
    (T : Triangulation W E F) (ι : V → W),
    Function.Injective ι ∧ ∀ x y, G.Adj x y → (graph T.edge Set.univ).Adj (ι x) (ι y)

end Lax420267.Sphere
