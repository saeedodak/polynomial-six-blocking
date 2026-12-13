import Lax420267Proofs.Growth

/-!
# Polynomial width for 6-blocking partitions

Theorems use exactly the graph, layering, planarity and path definitions
from the version 2 verification. The principal path theorem uses the actual
maximum degree and gives a single partition working for all paths.
-/
set_option autoImplicit false
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix

/--
---
conclusion: Lax420267.Treewidth.sixBlocking
---
Use the Helly property of subtrees to obtain a transversal meeting each
layer in at most $k$ vertices. Apply the separator construction in bands,
then contract the residual parts and lift a two-blocking partition.
-/
theorem treewidthChecked {V : Type} [Finite V] {G : SimpleGraph V} {k Δ : ℕ}
    (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (ltw : Treewidth.LayeredTreewidth G k) :
    HasBlocking G 6 (500 * 6300^3 * (3072*k*Nat.clog 2 (2*k*Δ))^4 * Δ^2 * (Δ+1)^24) := by
  obtain ⟨f,I,_,T,B,l,t,c,e,s⟩ := ltw
  exact Lax420267Proofs.PolynomialSix.layeredChecked hk hd deg (fromBags l t c e s)

/-- Sharper ceiling-logarithm bound for positive planar degree bounds. -/
theorem planarLogChecked {V : Type} [Finite V] {G : SimpleGraph V} {Δ : ℕ}
    (plane : Sphere.Planar G) (hd : 0 < Δ) (deg : DegreeAtMost G Δ) :
    HasBlocking G 6 (width 3 Δ) := by
  obtain ⟨f,h⟩ := layeredThree plane
  exact Lax420267Proofs.PolynomialSix.layeredChecked (by decide : 0 < 3) hd deg h

/-- The degree-27 polynomial applies even to graphs with maximum degree zero. -/
theorem planarChecked {V : Type} [Finite V] {G : SimpleGraph V} {Δ : ℕ}
    (plane : Sphere.Planar G) (deg : DegreeAtMost G Δ) :
    HasBlocking G 6 (10^33*(Δ+1)^27) := by
  by_cases z : Δ = 0
  · subst Δ
    exact enlarge (isolated deg) (by decide)
  have hd : 0 < Δ := Nat.pos_of_ne_zero z
  exact enlarge (planarLogChecked plane hd deg) (polynomialEstimate hd)

/-- The passage to mathlib paths works for any numerical width. -/
private theorem asPaths {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : ℕ} (bound : DegreeAtMost G G.maxDegree → HasBlocking G 6 F) :
    ∃ p : V → Set V,
      (∀ x, x ∈ p x ∧ (∀ y ∈ p x, p y = p x) ∧ (G.induce (p x)).Connected ∧
        (p x).ncard ≤ F) ∧
      ∀ x y, ∀ P : G.Walk x y, P.IsPath →
        Set.InjOn (fun i => p (P.getVert i)) (Set.Iic P.length) → P.length ≤ 6 := by
  have dg : DegreeAtMost G G.maxDegree := by
    intro x
    change (G.neighborSet x).ncard ≤ G.maxDegree
    have eq : (G.neighborSet x).ncard = Nat.card (G.neighborSet x) := by
      exact (Nat.card_coe_set_eq _).symm
    rw [eq,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
    exact G.degree_le_maxDegree x
  obtain ⟨p,pp,bl⟩ := bound dg
  refine ⟨p,?_,?_⟩
  · intro x
    obtain ⟨a,_,s,c,f⟩ := pp x trivial
    exact ⟨a,f,linkInduced c a,s⟩
  · intro x y P _ clean
    have step : Steps G P.getVert 0 P.length := fun _ _ i => P.adj_getVert_succ i
    have cl : Clean p P.getVert 0 P.length := by
      intro i j _ b c e
      exact b.ne (clean (b.le.trans c) c e)
    exact bl _ _ _ step (fun _ _ _ => trivial) cl

/-- Connected induced parts and all mathlib paths at the actual maximum degree. -/
theorem pathsChecked {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (plane : Sphere.Planar G) :
    ∃ p : V → Set V,
      (∀ x, x ∈ p x ∧ (∀ y ∈ p x, p y = p x) ∧ (G.induce (p x)).Connected ∧
        (p x).ncard ≤ 10^33*(G.maxDegree+1)^27) ∧
      ∀ x y, ∀ P : G.Walk x y, P.IsPath →
        Set.InjOn (fun i => p (P.getVert i)) (Set.Iic P.length) → P.length ≤ 6 :=
  asPaths G (Lax420267Proofs.PolynomialSix.planarChecked plane)

/-- The sharper bound, with singleton parts at degree zero. -/
theorem sharpChecked : Lax420267.Planar.Guarantee planarWidth := by
  intro V inst G dec plane
  apply asPaths G
  intro dg
  by_cases z : G.maxDegree = 0
  · rw [planarWidth,if_pos z]
    rw [z] at dg
    exact isolated dg
  rw [planarWidth,if_neg z]
  exact planarLogChecked plane (Nat.pos_of_ne_zero z) dg

/--
---
conclusion: Lax420267.Planar.polynomial
---
A breadth-first tree and its dual cotree give the layered transversal
bound with $k=3$. For positive degree, compare the logarithmic factor
with a linear bound. At degree zero use singletons.
-/
theorem mainChecked : Lax420267.Planar.Guarantee (fun Δ => 10^33*(Δ+1)^27) :=
  fun G _ h => Lax420267Proofs.PolynomialSix.pathsChecked G h

open Filter Asymptotics Real in
/--
---
conclusion: Lax420267.Growth.jointBound
---
Use width one at zero and the ceiling-logarithm bound at $k=3$ elsewhere.
The same function satisfies both the pointwise and asymptotic estimates.
-/
theorem combinedChecked :
    ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ Planar.Guarantee f ∧
      (∀ n, f n ≤ 10^33*(n+1)^27) ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^26 * (logb 2 n)^4) :=
  ⟨planarWidth, positive, sharpChecked, belowPoly, growthChecked⟩

end Lax420267Proofs.PolynomialSix
