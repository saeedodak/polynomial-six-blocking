import Lax278242.Graphs

/-!
---
title: Local size and displacement of a seven-edge closure
type: lemma
---
For a seed set $S$ in the induced graph on $A$, one can choose a superset
$C$ such that a walk of length at most seven cannot connect two distinct
components of $C$. Its size is at most $7|S|$. In a region $K$ with
external neighbours in $L$, at most $7|S\cap K|+12|L|$ vertices are used.
If $|S|\le 2^b$, any nonnegative integral height vanishing on the seeds
and changing by at most one on edges of $A$ is at most $(15+7b)/2$ on $C$.
-/

namespace Lax278242.Closure
open Lax278242.Graphs

axiom closureBounds {V : Type} [Finite V] (G : SimpleGraph V) {A S : Set V} (sa : S ⊆ A) :
    ∃ C : Set V, S ⊆ C ∧ C ⊆ A ∧ C.ncard ≤ 7*S.ncard ∧
      (∀ (v : ℕ → V) (l u : ℕ), l ≤ u → u ≤ l+7 → Steps G v l u →
        Inside A v l u → v l ∈ C → v u ∈ C → Link G C (v l) (v u)) ∧
      (∀ K L : Set V, (∀ x ∈ K, ∀ y ∈ A, G.Adj x y → y ∈ K ∪ L) →
        (C ∩ K).ncard ≤ 7*(S ∩ K).ncard + 12*L.ncard) ∧
      (∀ h : V → ℕ, (∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → h x ≤ h y + 1) →
        (∀ x ∈ S, h x = 0) → ∀ x ∈ C, ∀ b : ℕ, S.ncard ≤ 2^b → 2*h x ≤ 15+b*7)

end Lax278242.Closure
