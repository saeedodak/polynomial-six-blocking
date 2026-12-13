import Lax278242.Sphere
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
---
title: Polynomial width for 6-blocking partitions of planar graphs
type: theorem
---
One positive integer-valued function $f$ works for all finite planar graphs.
A graph of maximum degree $\Delta$ admits a connected partition with parts
of size at most $f(\Delta)$ in which every path visiting each part at most
once has at most six edges. The same function satisfies
$f(\Delta)\le 10^{33}(\Delta+1)^{27}$ at every degree and
$f(\Delta)=O(\Delta^{26}(\log_2\Delta)^4)$ as $\Delta$ tends to infinity.
In particular the degree-27 polynomial itself is a valid width function.
The partition is encoded by assigning each vertex its entire part. The path
test uses all indices from zero through its length, inclusive.
-/

namespace Lax278242.Result
open Real Filter Asymptotics

def Guarantee (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Sphere.Planar G → ∃ p : V → Set V,
      (∀ x, x ∈ p x ∧ (∀ y ∈ p x, p y = p x) ∧ (G.induce (p x)).Connected ∧
        (p x).ncard ≤ f G.maxDegree) ∧
      ∀ x y, ∀ P : G.Walk x y, P.IsPath →
        Set.InjOn (fun i => p (P.getVert i)) (Set.Iic P.length) → P.length ≤ 6

axiom main :
    ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ Guarantee f ∧
      (∀ n, f n ≤ 10^33*(n+1)^27) ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^26 * (logb 2 n)^4)

/-- The uniform degree-27 bound, including graphs with no edges. -/
axiom polynomial : Guarantee (fun Δ => 10^33*(Δ+1)^27)

end Lax278242.Result
