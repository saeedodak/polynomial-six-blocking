import Lax790473Proofs.Band
import Lax790473.Closure
import Lax790473.Boundary
import Lax790473.Pairs
import Lax790473.BandLemma

open Set Lax790473.Graphs Lax790473.Separators Lax790473.Transversal Lax790473Proofs
namespace Lax790473Proofs.PolynomialSix

/--
---
conclusion: Lax790473.Closure.closureBounds
---
Choose a maximal set satisfying both the component count and the height inequalities. A short join with fresh interior preserves both.
-/
theorem closureBounds {V : Type} [Finite V] (G : SimpleGraph V) {A S : Set V} (sa : S ⊆ A) :
    ∃ C : Set V, S ⊆ C ∧ C ⊆ A ∧ C.ncard ≤ 7*S.ncard ∧
      (∀ (v : ℕ → V) (l u : ℕ), l ≤ u → u ≤ l+7 → Steps G v l u →
        Inside A v l u → v l ∈ C → v u ∈ C → Link G C (v l) (v u)) ∧
      (∀ K L : Set V, (∀ x ∈ K, ∀ y ∈ A, G.Adj x y → y ∈ K ∪ L) →
        (C ∩ K).ncard ≤ 7*(S ∩ K).ncard + 12*L.ncard) ∧
      (∀ h : V → ℕ, (∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → h x ≤ h y + 1) →
        (∀ x ∈ S, h x = 0) → ∀ x ∈ C, ∀ b : ℕ, S.ncard ≤ 2^b → 2*h x ≤ 15+b*7) := by
  obtain ⟨C,c⟩ := close G sa
  exact ⟨C,c.good.1,c.good.2.1,c.size,c.sep,fun _ _ f => c.localSize f,
    fun _ sl z _ hx _ sz => c.spread sl z hx sz⟩

/--
---
conclusion: Lax790473.Boundary.extendMarks
---
Split large marked sets by balanced separations and mark the separator on both sides. A stronger bound saves four times the separator order in the induction.
-/
theorem extendMarks {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}
    {A W : Set V} (bal : Balanced G A t) (ht : 0 < t) (wa : W ⊆ A) :
    ∃ P : Set V, W ⊆ P ∧ P ⊆ A ∧ P.ncard ≤ 2*W.ncard ∧
      ∀ x ∈ A \ P, ∃ K L : Set V, x ∈ K ∧ K ⊆ A \ P ∧ L ⊆ P ∧ L.ncard ≤ 15*t ∧
        ∀ i ∈ K, ∀ j ∈ A, G.Adj i j → j ∈ K ∪ L := by
  obtain ⟨P,w,p,s,_,cut⟩ := prescribe bal ht Subset.rfl wa
  exact ⟨P,w,p,s,cut⟩

/--
---
conclusion: Lax790473.Pairs.twoBlocking
---
Construct detached levels and take connected components within level zero and each pair of successive levels starting at an odd index.
-/
theorem twoBlocking {V : Type} [Finite V] {G : SimpleGraph V} {A : Set V} {t D : ℕ}
    (ht : 0 < t) (hd : 0 < D) (deg : DegreeAtMost G D) (thin : Thin G A t) :
    ∃ p, Parts G A p (1350*t*D^2) ∧ Blocking G A p 2 := by
  obtain ⟨d,h⟩ := detached ht hd deg (balanced thin)
  have size := pairParts h
  rw [show 90*t*D*(15*D) = 1350*t*D^2 by ring] at size
  exact ⟨_,size,pairBlock h⟩

/--
---
conclusion: Lax790473.BandLemma.inBand
---
In each call close the outer seeds and then the central seeds. Use the local size bound twice to control the next prescribed sets. On a clean path, four vertices on one side of the first deleted vertex are impossible.
-/
theorem inBand {V : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
    {t Δ a b : ℕ} {g : V → ℕ} (ht : 0 < t) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (lay : Layering G g) (bal : Balanced G A t)
    (num : 16*(21000*t*((Δ+1)^4)^2)*(Δ+1)^4 ≤ 2^b) (ba : 15+b*7 ≤ 2*a) :
    ∃ p, Parts G A p (16*(21000*t*((Δ+1)^4)^2)*(Δ+1)^4) ∧ Blocking G A p 6 ∧
      ∀ x ∈ A, (∀ y ∈ p x, g y ≤ 2*a) ∨
        ((p x).ncard ≤ 21000*t*((Δ+1)^4)^2 ∧ ∀ y ∈ p x, 0 < g y) := by
  have hm : 21000*t*((Δ+1)^4)^2 = small t Δ := by unfold small limit; ring
  rw [hm] at num ⊢
  have work : ∃ p, Pack G A ∅ p g a t Δ := by
    apply componentPack
    intro x h
    exact bandPack bal ht hd deg lay num ba (compSub G _ x) ⟨x,reflL G h⟩ (by simp)
  obtain ⟨p,h⟩ := work
  refine ⟨p,h.parts,?_,h.site⟩
  intro v l u st va cl
  by_contra! hbad
  have short : Short G p v l (l+7) :=
    ⟨subSteps st le_rfl (by omega),subClean cl le_rfl (by omega),le_rfl⟩
  have := (h.count _ _ _ short (subIn va le_rfl (by omega))).1
  omega

end Lax790473Proofs.PolynomialSix
