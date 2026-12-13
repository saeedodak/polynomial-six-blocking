import Lax790473.Separators

/-!
---
title: A small extension of the prescribed set
type: lemma
---
Under the balanced separation hypothesis of order $t$, each prescribed
set $W$ in $A$ extends to a set $P$ of size at most $2|W|$. Each remaining
vertex belongs to a region outside $P$ whose external neighbours in $A$
belong to a set of at most $15t$ vertices of $P$.
-/

namespace Lax790473.Boundary
open Lax790473.Graphs Lax790473.Separators

axiom extendMarks {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {A W : Set V} (bal : Balanced G A t) (ht : 0 < t) (wa : W ⊆ A) :
    ∃ P : Set V, W ⊆ P ∧ P ⊆ A ∧ P.ncard ≤ 2*W.ncard ∧
      ∀ x ∈ A \ P, ∃ K L : Set V, x ∈ K ∧ K ⊆ A \ P ∧ L ⊆ P ∧ L.ncard ≤ 15*t ∧
        ∀ i ∈ K, ∀ j ∈ A, G.Adj i j → j ∈ K ∪ L

end Lax790473.Boundary
