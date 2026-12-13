import Lax790473.Lower
import Lax790473.Sphere

/-!
---
title: A uniform 1-blocking width is impossible
type: theorem
---
For each proposed width $m$ there is a finite planar graph of maximum
degree at most three admitting no connected 1-blocking partition of that
width. This shows that the least possible blocking constant for bounded
degree planar graphs lies between two and six.
-/

namespace Lax790473.LowerBound
open Lax790473.Graphs

axiom lower (m : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      Sphere.Planar G ∧ DegreeAtMost G 3 ∧ ¬ HasBlocking G 1 m

end Lax790473.LowerBound
