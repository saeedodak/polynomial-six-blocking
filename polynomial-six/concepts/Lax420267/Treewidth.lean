import Lax420267.Graphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Log

/-!
---
title: Six-blocking partitions for bounded layered treewidth
type: theorem
---
A graph has layered treewidth at most $k$ if it admits a layering and a finite
tree decomposition in which each bag meets each layer in at most $k$ vertices.
The bags containing a given vertex form a nonempty connected subtree, and
some bag contains both ends of each edge. On a finite graph an integer
layering can be translated to a natural-valued one.

For $k,\Delta\ge 1$, every finite simple graph of layered treewidth at most
$k$ and maximum degree at most $\Delta$ has a connected $6$-blocking
partition of width at most $500\cdot 6300^3 t^4\Delta^2(\Delta+1)^{24}$,
where $t=3072k\lceil\log_2(2k\Delta)\rceil$.
-/

namespace Lax420267.Treewidth

open Lax420267.Graphs

def LayeredTreewidth {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (f : V → ℕ) (I : Type) (_ : Finite I) (T : SimpleGraph I) (B : I → Set V),
    Layering G f ∧ T.IsTree ∧
    (∀ x, (T.induce {i | x ∈ B i}).Connected) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i) ∧
    ∀ i j, {x | x ∈ B i ∧ f x = j}.ncard ≤ k

axiom sixBlocking {V : Type} [Finite V] {G : SimpleGraph V} {k Δ : ℕ}
    (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (ltw : LayeredTreewidth G k) :
    HasBlocking G 6 (500 * 6300^3 * (3072*k*Nat.clog 2 (2*k*Δ))^4 * Δ^2 * (Δ+1)^24)

end Lax420267.Treewidth
