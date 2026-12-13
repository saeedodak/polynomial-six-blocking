import Lax278242Proofs
import Lean.Util.CollectAxioms

/-!
Run from proofs/ after a Lax build with
  lake env lean ../verification/Audit.lean
The tests below refer to proof declarations, not the concept axioms.
-/
set_option autoImplicit false
open Lax278242 Lax278242Proofs.PolynomialSix Real Filter Asymptotics

-- Expanded statement of the planar part of Theorem 1. The same f witnesses
-- the path condition, the uniform polynomial and the asymptotic estimate.
example :
    ∃ f : ℕ → ℕ, (∀ n, 0 < f n) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Sphere.Planar G → ∃ p : V → Set V,
          (∀ x, x ∈ p x ∧ (∀ y ∈ p x, p y = p x) ∧ (G.induce (p x)).Connected ∧
            (p x).ncard ≤ f G.maxDegree) ∧
          ∀ x y, ∀ P : G.Walk x y, P.IsPath →
            Set.InjOn (fun i => p (P.getVert i)) (Set.Iic P.length) → P.length ≤ 6) ∧
      (∀ n, f n ≤ 10^33*(n+1)^27) ∧
      (fun n : ℕ => (f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ)^26 * (logb 2 n)^4) :=
  combinedChecked

example {V : Type} [Finite V] {G : SimpleGraph V} {k Δ : ℕ}
    (hk : 0 < k) (hd : 0 < Δ) (deg : Graphs.DegreeAtMost G Δ)
    (ltw : Treewidth.LayeredTreewidth G k) :
    Graphs.HasBlocking G 6 (500 * 6300^3 * (3072*k*Nat.clog 2 (2*k*Δ))^4 * Δ^2 * (Δ+1)^24) :=
  treewidthChecked hk hd deg ltw

example (t D : ℕ) : small t D = 21000*t*((D+1)^4)^2 := by
  unfold small limit
  ring
example (t D : ℕ) : large t D = 336000*t*(D+1)^12 := by
  unfold large small limit
  ring
example : 1350 * 960^4 * 21000^3 ≤ (500 * 3072^4 * 6300^3 : ℕ) := by decide
example : 500 * 6300^3 * 9216^4 * 256 < (10^33 : ℕ) := by decide

-- Only arithmetic in the discussion of the cited product theorem.
example : Nat.choose (2*6+5+3) 3 - 1 = 1139 := by decide

#print axioms Lax278242Proofs.PolynomialSix.combinedChecked
#print axioms Lax278242Proofs.PolynomialSix.treewidthChecked
#print axioms Lax278242Proofs.PolynomialSix.mainChecked

set_option maxHeartbeats 8000000 in
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [``Lax278242Proofs.balanced, ``Lax278242Proofs.detached,
    ``Lax278242Proofs.layeredThree, ``Lax278242Proofs.lower, ``Lax278242Proofs.obstruction,
    ``closureBounds, ``extendMarks, ``twoBlocking, ``inBand,
    ``treewidthChecked, ``combinedChecked, ``mainChecked]
  for t in targets do
    for ax in (← collectAxioms t) do
      unless allowed.contains ax do throwError m!"Unexpected axiom {ax} in {t}"
  logInfo m!"Checked {targets.length} proof declarations for extra axioms."
  let env ← getEnv
  for (target,extra) in [(``combinedChecked, [``Lax278242Proofs.layeredThree, ``growthChecked,
      ``polynomialEstimate, ``Lax278242Proofs.linkInduced]),
      (``treewidthChecked,[``Lax278242Proofs.fromBags])] do
    let mut seen : NameSet := {}
    let mut todo := [target]
    for _ in [:1000] do
      if todo.isEmpty then break
      let mut more : List Name := []
      for n in todo do
        if seen.contains n then continue
        seen := seen.insert n
        let some i := env.getModuleIdxFor? n | continue
        let m := env.header.moduleNames[i]!
        if (`Lax278242Proofs).isPrefixOf m then
          let some info := env.find? n | throwError m!"Missing constant {n}"
          more := info.getUsedConstantsAsSet.toList ++ more
      todo := more
    unless todo.isEmpty do throwError "Incomplete dependency traversal"
    for n in extra ++ [``mergeAccount, ``Closed.spread, ``prescribe, ``makeRound, ``nextSize,
        ``countRound, ``bandPack, ``fill, ``compareWidth, ``Lax278242Proofs.balanced,
        ``Lax278242Proofs.detached, ``Lax278242Proofs.pairBlock, ``Lax278242Proofs.liftPairs] do
      unless seen.contains n do throwError m!"Missing proof step {n} in {target}"
    logInfo m!"Verified the proof dependencies of {target}."

