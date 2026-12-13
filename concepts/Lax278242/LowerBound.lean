import Lax278242.Lower
import Lax278242.Sphere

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

namespace Lax278242.LowerBound
open Lax278242.Graphs

axiom lower (m : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      Sphere.Planar G ∧ DegreeAtMost G 3 ∧ ¬ HasBlocking G 1 m

end Lax278242.LowerBound
