import Lax790473Proofs.Basic
import Lax790473Proofs.Power

open Lax790473.Graphs
namespace Lax790473Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

variable [Finite V] {S C : Set V}

/-- A region with entrance vertices, and an integer height vanishing off
the region. The entrances in each current component are its mass. -/
structure Gauge (G : SimpleGraph V) (A S : Set V) where
  region : Set V
  mark : Set V
  ht : V → ℕ
  slow : Slow G A ht
  zero : ∀ x ∈ S, ht x = 0
  out : ∀ x ∈ A, x ∉ region → ht x = 0
  seed : ∀ x ∈ S, x ∈ region → x ∈ mark
  enter : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → x ∉ region → y ∈ region → y ∈ mark

/-- A partial closure obeys the height budget for every gauge simultaneously.
This allows the same construction to control both depth and layer coordinates. -/
def Good (G : SimpleGraph V) (A S C : Set V) : Prop :=
  S ⊆ C ∧ C ⊆ A ∧ ∀ g : Gauge G A S, ∀ x ∈ C, x ∈ g.region →
    Budget (g.ht x) (comp G C x ∩ g.mark).ncard

def Separated (G : SimpleGraph V) (A C : Set V) : Prop :=
  ∀ (v : ℕ → V) (l u : ℕ), l ≤ u → u ≤ l+7 → Steps G v l u →
    Inside A v l u → v l ∈ C → v u ∈ C → Link G C (v l) (v u)

theorem crossMass {D : Set V} (da : D ⊆ A) (g : Gauge G A S)
    (h : Link G D x y) (hx : x ∉ g.region) (hy : y ∈ g.region) :
    0 < (comp G D y ∩ g.mark).ncard := by
  apply (Set.ncard_pos).mpr
  by_contra hn
  have hh : Link G (comp G D y) x y :=
    connComp G D y _ (symL h) _ (reflL G h.2.1)
  apply hh.2.2 (fun t => t ∉ g.region) hx _ hy
  intro i hi j hj e ni rj
  exact hn ⟨j,hj,g.enter i (da hi.2.1) j (da hj.2.1) e ni rj⟩

theorem joinMass {D : Set V} (cd : C ⊆ D) (nx : ¬ Link G C x y)
    (ex : Link G D z x) (ey : Link G D z y) (T : Set V) :
    (comp G C x ∩ T).ncard + (comp G C y ∩ T).ncard ≤ (comp G D z ∩ T).ncard := by
  have dis : Disjoint (comp G C x ∩ T) (comp G C y ∩ T) :=
    Set.disjoint_left.mpr fun _ a b => nx (transL a.1 (symL b.1))
  rw [← Set.ncard_union_eq dis]
  apply Set.ncard_mono
  rintro t (a|a)
  · exact ⟨transL ex (monoL a.1 cd),a.2⟩
  · exact ⟨transL ey (monoL a.1 cd),a.2⟩

def track (v : ℕ → V) (l u : ℕ) := {x | ∃ i, l ≤ i ∧ i ≤ u ∧ v i = x}

theorem mergeGood (gc : Good G A S C) (st : Steps G v l u) (va : Inside A v l u)
    (short : u ≤ l+7) (cl : v l ∈ C) (cu : v u ∈ C) (ne : ¬ Link G C (v l) (v u)) :
    Good G A S (C ∪ track v l u) := by
  let D := C ∪ track v l u
  have cd : C ⊆ D := Set.subset_union_left
  have da : D ⊆ A := by
    rintro z (h|⟨i,a,b,rfl⟩)
    · exact gc.2.1 h
    · exact va i a b
  refine ⟨gc.1.trans cd, da, ?_⟩
  rintro g z (h|⟨i,a,b,rfl⟩) hz
  · apply budgetMono (gc.2.2 g z h hz)
    exact Set.ncard_mono fun _ k => ⟨monoL k.1 cd,k.2⟩
  have vd : Inside D v l u := fun j c d => Or.inr ⟨j,c,d,rfl⟩
  have ll := walkL (subSteps st le_rfl b) (subIn vd le_rfl b) a
  have rr := walkL (subSteps st a le_rfl) (subIn vd a le_rfl) b
  have left := slope g.slow (subSteps st le_rfl b) (subIn va le_rfl b) a
  have right := slope g.slow (subSteps st a le_rfl) (subIn va a le_rfl) b
  by_cases le : v l ∈ g.region
  · by_cases ri : v u ∈ g.region
    · exact budgetJoin (by omega) (gc.2.2 g _ cl le) (gc.2.2 g _ cu ri)
        (joinMass cd ne (symL ll) rr g.mark)
    · have := g.out _ (gc.2.1 cu) ri
      exact budgetSmall (by omega) (crossMass da g (symL rr) ri hz)
  · have := g.out _ (gc.2.1 cl) le
    exact budgetSmall (by omega) (crossMass da g ll le hz)


end Lax790473Proofs
