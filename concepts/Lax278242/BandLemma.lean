import Lax278242.Separators

/-!
---
title: Six-blocking partitions in a band
type: lemma
---
Let $q=(\Delta+1)^4$, $M=21000tq^2$ and $N=16Mq$. Under the
balanced separation hypothesis on $A$, suppose $N\le 2^b$ and
$15+7b\le2a$. For a layering $g$ and maximum degree at most $\Delta$,
the band admits a connected 6-blocking partition of width at most $N$.
Every part either lies in $g\le2a$, or has at most $M$ vertices and
avoids level zero.
-/

namespace Lax278242.BandLemma
open Lax278242.Graphs Lax278242.Separators

axiom inBand {V : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
    {t Δ a b : ℕ} {g : V → ℕ} (ht : 0 < t) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (lay : Layering G g) (bal : Balanced G A t)
    (num : 16*(21000*t*((Δ+1)^4)^2)*(Δ+1)^4 ≤ 2^b) (ba : 15+b*7 ≤ 2*a) :
    ∃ p, Parts G A p (16*(21000*t*((Δ+1)^4)^2)*(Δ+1)^4) ∧ Blocking G A p 6 ∧
      ∀ x ∈ A, (∀ y ∈ p x, g y ≤ 2*a) ∨
        ((p x).ncard ≤ 21000*t*((Δ+1)^4)^2 ∧ ∀ y ∈ p x, 0 < g y)

end Lax278242.BandLemma
