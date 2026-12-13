import Lax278242.Transversal

/-!
---
title: Finite planar graphs via sphere triangulations
type: definition
---
We use combinatorial planarity. A graph is planar if it is isomorphic to a
subgraph of the one-skeleton of a finite triangulation of the sphere. Extra
vertices are allowed, including for disconnected and small graphs.

A triangulation is specified by its edges and triangular faces. The edges
are exactly the sides of faces, each in two faces. At each vertex the incident
triangles form a cycle, expressed by connectivity through incident edges
even after omitting any one of them. The one-skeleton is connected and the
Euler characteristic is two. These are combinatorial surface conditions.
No geometric realization or forbidden-minor characterization is used.
-/

namespace Lax278242.Sphere
open Lax278242.Graphs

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

end Lax278242.Sphere
