import Lax420267.Planar
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
---
title: One width function with both bounds
type: theorem
---
There exists a single function $f\colon\mathbb{N}\to\mathbb{N}$ with
$f(n)>0$ for every $n$ such that each finite planar graph in the
sphere-triangulation sense admits a connected $6$-blocking partition of
width at most $f(\Delta)$, where $\Delta$ is its maximum degree.
For every $n\ge 0$, $f(n)\le 10^{33}(n+1)^{27}$.
In addition, $f(n)=O(n^{26}(\log_2 n)^4)$ as $n$ tends to infinity
through the natural numbers.
-/

namespace Lax420267.Growth

open Filter Asymptotics Real

axiom jointBound :
    ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ Planar.Guarantee f ∧
      (∀ n, f n ≤ 10^33*(n+1)^27) ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^26 * (logb 2 n)^4)

end Lax420267.Growth
