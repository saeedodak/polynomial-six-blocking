import Lax278242.Graphs

/-!
---
title: Bands of layers and residual partitions
type: definition
---
The vertices at layer distance at most $R$ from a selected layer form a band.
Outside the selected layers the residual condition asks for a connected
2-blocking coarsening of any given connected partition of width at most $M$.
The function rise rounds up seven halves times the binary logarithm.
-/
namespace Lax278242.Geometry
open Lax278242.Graphs
variable {V : Type}
def Band (g : V → ℕ) (R : ℕ) := {x | g x ≤ R}
def Residual (G : SimpleGraph V) (g : V → ℕ) (M F : ℕ) : Prop :=
  ∀ Z : Set V, (∀ x ∈ Z, 0 < g x) → ∀ q : V → Set V, Parts G Z q M →
    ∃ p : V → Set V, Parts G Z p F ∧ Blocking G Z p 2 ∧
      ∀ x ∈ Z, ∀ y ∈ q x, p x = p y

/-- Ceiling of seven halves times the binary logarithm, for positive inputs. -/
def rise (m : ℕ) := (Nat.clog 2 (m^7) + 1)/2

end Lax278242.Geometry
