import Lax278242.Graphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: Polynomial width at bounded layered treewidth
type: theorem
---
For positive integers $k,\Delta$, a finite graph of maximum degree at most
$\Delta$ and layered treewidth at most $k$ admits a connected 6-blocking
partition of width at most $500\cdot6300^3(3072kb)^4\Delta^2(\Delta+1)^{24}$
where $b=\lceil\log_2(2k\Delta)\rceil$. A tree decomposition witnesses the
hypothesis if each bag contains at most $k$ vertices of each layer.
-/


namespace Lax278242.Treewidth
open Lax278242.Graphs

def LayeredTreewidth {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → ℕ) (I : Type) (_ : Finite I) (T : SimpleGraph I) (B : I → Set V),
    Layering G f ∧ T.IsTree ∧
    (∀ x, (T.induce {i | x ∈ B i}).Connected) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) ∧
    ∀ i j, {x | x ∈ B i ∧ f x = j}.ncard ≤ k

axiom treewidthSix {V : Type} [Finite V] {G : SimpleGraph V} {k Δ : ℕ}
    (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (ltw : LayeredTreewidth G k) : HasBlocking G 6
      (500 * 6300^3 * (3072*k*Nat.clog 2 (2*k*Δ))^4 * Δ^2 * (Δ+1)^24)

end Lax278242.Treewidth
