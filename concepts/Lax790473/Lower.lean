import Lax790473.Graphs
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: A binary tree obstruction to one-blocking
type: theorem
---
On a complete binary tree of height $m$, every connected 1-blocking
partition has a part of size at least $m+1$. The vertices are numbered in
breadth-first order from zero. The maximum degree is at most three.
-/

namespace Lax790473.Lower
open Lax790473.Graphs

def Child (i j : ℕ) := j = 2*i+1 ∨ j = 2*i+2

def binary (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := Child x.val y.val ∨ Child y.val x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by unfold Child at h; omega⟩

axiom obstruction (m : ℕ) :
    let T := binary (2^(m+1)-1)
    T.IsTree ∧ DegreeAtMost T 3 ∧ ¬HasBlocking T 1 m

end Lax790473.Lower
