import Lax790473.Sphere

/-!
---
title: Three vertices per layer suffice for a planar transversal
type: theorem
---
For a finite planar graph, there is a layering such that every pairwise
intersecting family of nonempty connected vertex sets can be met by a
set containing at most three vertices in each layer.
-/
namespace Lax790473.Planar
open Lax790473.Sphere Lax790473.Transversal
axiom layeredThree {V : Type} [Finite V] {G : SimpleGraph V}
    (plane : Sphere.Planar G) : ∃ f, Layered G f 3
end Lax790473.Planar
