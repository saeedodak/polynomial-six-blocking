import Lax420267.Sphere
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: An explicit polynomial bound for planar graphs
type: theorem
---
Every finite simple graph that is planar in the sphere-triangulation sense,
with maximum degree $\Delta$, has a connected partition with at most
$10^{33}(\Delta+1)^{27}$ vertices in each part. Every path visiting each
part at most once has at most six edges. The same partition works for
all paths. At degree zero one may take singleton parts.

For a function $f$, the guarantee uses the actual maximum degree of the
graph and the bound $f(\Delta)$. Paths are simple graph walks satisfying
the path predicate, and the part map is injective on the index interval
from zero through the length of the path.
-/

namespace Lax420267.Planar

def Guarantee (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Sphere.Planar G → ∃ p : V → Set V,
      (∀ x, x ∈ p x ∧ (∀ y ∈ p x, p y = p x) ∧ (G.induce (p x)).Connected ∧
        (p x).ncard ≤ f G.maxDegree) ∧
      ∀ x y, ∀ P : G.Walk x y, P.IsPath →
        Set.InjOn (fun i => p (P.getVert i)) (Set.Iic P.length) → P.length ≤ 6

axiom polynomial : Guarantee (fun Δ => 10^33*(Δ+1)^27)

end Lax420267.Planar
