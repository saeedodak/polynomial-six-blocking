import Lax278242Proofs.Tree
import Lax278242Proofs.Merge

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax278242.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

open Lax278242.Geometry

def cell (A : Set V) (d : V → ℕ) (x : V) :=
  {y | y ∈ A ∧ (d y + 1)/2 = (d x + 1)/2}

def pairs (G : SimpleGraph V) (A : Set V) (d : V → ℕ) (x : V) :=
  comp G (cell A d x) x

omit [Finite V] in
theorem pairEq (h : Link G (cell A d x) x y) :
    pairs G A d x = pairs G A d y := by
  have eq : cell A d y = cell A d x := by unfold cell; rw [h.2.1.2]
  unfold pairs
  rw [eq,eqComp h]

theorem pairParts (lv : Levels G A d w D) : Parts G A (pairs G A d) (w*D) := by
  intro x hx
  let C := pairs G A d x
  let b := 2*((d x+1)/2)-1
  have h : ∀ y ∈ C, y ∈ A ∧ b ≤ d y ∧ d y ≤ b+1 := by
    intro y hy
    obtain ⟨a,k⟩ := hy.2.1
    unfold b
    exact ⟨a,by omega,by omega⟩
  refine ⟨reflL _ ⟨hx,rfl⟩,fun y a => (h _ a).1,?_,connComp _ _ _,fun _ a => (pairEq a).symm⟩
  have bound := lv.2.2 C (fun _ a => (h _ a).1) (connComp _ _ _) b (fun _ a => (h _ a).2.1) 1
  rw [pow_one] at bound
  exact le_trans (ncard_mono (show C ⊆ {y | y ∈ C ∧ d y ≤ b+1} from
    fun _ a => ⟨a,(h _ a).2.2⟩)) bound

omit [Finite V] in
theorem pairBlock (lv : Levels G A d w D) : Blocking G A (pairs G A d) 2 := by
  intro v l u st va cl
  by_contra hn
  have dif : ∀ i, l ≤ i → i < u → (d (v i)+1)/2 ≠ (d (v (i+1))+1)/2 := by
    intro i a b eq
    exact cl i (i+1) a (by omega) b (pairEq (edgeL ⟨va _ a b.le,rfl⟩
      ⟨va _ (by omega) b,eq.symm⟩ (st i a b)))
  have diff : ∀ i, l ≤ i → i < u →
      d (v i) ≤ d (v (i+1)) + 1 ∧ d (v (i+1)) ≤ d (v i) + 1 := by
    intro i a b
    exact ⟨lv.1 (va _ a b.le) (va _ (by omega) b) (st _ a b),
           lv.1 (va _ (by omega) b) (va _ a b.le) (st _ a b).symm⟩
  have no : ∀ i, l ≤ i → i+2 ≤ u → d (v (i+1)) = d (v i)+1 →
      d (v (i+1)) = d (v (i+2))+1 → False := by
    intro i a b m n
    have link := lv.2.1 _ (va (i+1) (by omega) (by omega)) _ (va i a (by omega))
      _ (va (i+2) (by omega) b) (st i a (by omega)).symm (st (i+1) (by omega) b) m n
    apply cl _ _ a (show i < i+2 by omega) b
    exact pairEq (monoL link fun y h => ⟨h.1,by rw [h.2]⟩)
  have := diff l le_rfl (by omega)
  have := diff (l+1) (by omega) (by omega)
  have := diff (l+2) (by omega) (by omega)
  have := dif l le_rfl (by omega)
  have := dif (l+1) (by omega) (by omega)
  have := dif (l+2) (by omega) (by omega)
  have e1 : d (v (l+1+1)) = d (v (l+2)) := rfl
  have e2 : d (v (l+1+2)) = d (v (l+2+1)) := rfl
  by_cases a : d (v (l+1)) = d (v l)+1
  · exact no l le_rfl (by omega) a (by omega)
  exact no (l+1) (by omega) (by omega) (by omega) (by omega)

end Lax278242Proofs
