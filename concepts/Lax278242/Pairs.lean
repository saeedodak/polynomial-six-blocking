import Lax278242.Transversal

/-!
---
title: Two-blocking from bounded transversals
type: lemma
---
If every pairwise intersecting family of connected sets in $A$ has a
transversal of size at most $t$, and the maximum degree is at most $D$,
then the induced graph on $A$ has a connected 2-blocking partition of
width at most $1350tD^2$, for positive $t,D$.
-/

namespace Lax278242.Pairs
open Lax278242.Graphs Lax278242.Transversal

axiom twoBlocking {V : Type} [Finite V] {G : SimpleGraph V} {A : Set V} {t D : ℕ}
    (ht : 0 < t) (hd : 0 < D) (deg : DegreeAtMost G D) (thin : Thin G A t) :
    ∃ p, Parts G A p (1350*t*D^2) ∧ Blocking G A p 2

end Lax278242.Pairs
