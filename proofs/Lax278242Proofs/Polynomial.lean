import Lax278242Proofs.Decomposition
import Lax278242Proofs.Growth

/-!
Polynomial width for 6-blocking partitions.
The proof terms below use proved lemmas directly, including the planar
transversal construction and the bounded-treewidth argument.
-/

set_option autoImplicit false
open Set Lax278242 Lax278242.Graphs Lax278242Proofs
namespace Lax278242Proofs.PolynomialSix

/--
---
conclusion: Lax278242.Treewidth.treewidthSix
---
Use the subtrees of bags that meet connected vertex sets to obtain the layered transversal property, then apply the two closures in each band.
-/
theorem treewidthChecked {V : Type} [Finite V] {G : SimpleGraph V} {k Δ : ℕ}
    (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (ltw : Treewidth.LayeredTreewidth G k) :
    HasBlocking G 6 (500 * 6300^3 * (3072*k*Nat.clog 2 (2*k*Δ))^4 * Δ^2 * (Δ+1)^24) := by
  obtain ⟨f,I,_,T,B,l,t,c,e,s⟩ := ltw
  exact PolynomialSix.layeredChecked hk hd deg (fromBags l t c e s)

/-- Sharper ceiling-logarithm bound for positive planar degree bounds. -/
theorem planarLogChecked {V : Type} [Finite V] {G : SimpleGraph V} {Δ : ℕ}
    (plane : Sphere.Planar G) (hd : 0 < Δ) (deg : DegreeAtMost G Δ) :
    HasBlocking G 6 (width 3 Δ) := by
  obtain ⟨f,h⟩ := layeredThree plane
  exact PolynomialSix.layeredChecked (by decide : 0 < 3) hd deg h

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
  asPaths G (PolynomialSix.planarChecked plane)

/-- The sharper bound, with singleton parts at degree zero. -/
theorem sharpChecked : Lax278242.Result.Guarantee planarWidth := by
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
conclusion: Lax278242.Result.polynomial
---
Enlarge the logarithmic bound to the degree-27 polynomial and translate the
partition to connected induced subgraphs and ordinary mathlib paths.
-/
theorem mainChecked : Lax278242.Result.Guarantee (fun Δ => 10^33*(Δ+1)^27) :=
  fun G _ h => PolynomialSix.pathsChecked G h

open Filter Asymptotics Real in
/--
---
conclusion: Lax278242.Result.main
---
Use the layered transversal on a finite sphere triangulation and the same positive witness for both width estimates. At degree zero take singletons.
-/
theorem combinedChecked :
    ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧ Result.Guarantee f ∧
      (∀ n, f n ≤ 10^33*(n+1)^27) ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^26 * (logb 2 n)^4) :=
  ⟨planarWidth, positive, sharpChecked, belowPoly, growthChecked⟩

end Lax278242Proofs.PolynomialSix
