import Lax278242Proofs.Tetra
import Lax278242Proofs.Subdivision
import Lax278242Proofs.Binary
import Lax278242.LowerBound

open Lax278242.Graphs Lax278242.Sphere Lax278242.Lower Set Sum
namespace Lax278242Proofs
open Mesh

theorem finiteEmbedding (n : ℕ) :
    ∃ (W E F : Type) (_ : Finite W) (_ : Finite E) (_ : Finite F)
      (T : Triangulation W E F) (ι : ℕ → W),
      InjOn ι (Iio n) ∧ ∀ i j, i < n → j < n → Child i j →
        (graph T.edge univ).Adj (ι i) (ι j) := by
  induction n with
  | zero =>
    exact ⟨_,_,_,_,_,_,tetra,fun _ => 0,
      fun i hi => False.elim (Nat.not_lt_zero i hi),fun i _ h => False.elim (Nat.not_lt_zero i h)⟩
  | succ n ih =>
    obtain ⟨W,E,F,_,_,_,T,ι,inj,edge⟩ := ih
    obtain ⟨t,ht⟩ := T.incident (ι ((n-1)/2))
    let g : ℕ → W ⊕ F := fun i => if i = n then inr t else inl (ι i)
    refine ⟨_,_,_,_,_,_,refineAll T,g,?_,?_⟩
    · intro i hi j hj eq
      change i < n+1 at hi
      change j < n+1 at hj
      unfold g at eq
      split_ifs at eq <;> try contradiction
      · omega
      exact inj (show i < n by omega) (show j < n by omega) (inl.inj eq)
    · intro i j _ h c
      have v : i < j := by unfold Child at c; omega
      unfold g
      rw [if_neg (show i ≠ n by omega)]
      by_cases hj : j = n
      · rw [if_pos hj]
        have e : i = (n-1)/2 := by unfold Child at c; omega
        rw [e]
        exact midAdj T ht
      rw [if_neg hj]
      exact oldAdj T (edge i j (by omega) (by omega) c)

theorem binaryPlanar (n : ℕ) : Planar (binary n) := by
  obtain ⟨W,E,F,_,_,_,T,f,inj,edge⟩ := finiteEmbedding n
  refine ⟨W,E,F,_,_,_,T,fun i => f i.val,
    fun x y h => Fin.ext (inj x.isLt y.isLt h),?_⟩
  rintro x y (h|h)
  · exact edge _ _ x.isLt y.isLt h
  · exact (edge _ _ y.isLt x.isLt h).symm

theorem lowerFrom (binaryBound : type_of% @obstruction) (m : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      Planar G ∧ DegreeAtMost G 3 ∧ ¬ HasBlocking G 1 m :=
  ⟨Fin (2^(m+1)-1),inferInstance,_,binaryPlanar _,(binaryBound m).2⟩

/--
---
conclusion: Lax278242.LowerBound.lower
---
Starting with a tetrahedron, insert a new centre into each triangular face
and join it to the three corners. At every stage any old vertex has a fresh
neighbour, so the binary tree embeds one vertex at a time. The binary tree
obstruction then applies.
-/
theorem lower (m : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      Planar G ∧ DegreeAtMost G 3 ∧ ¬ HasBlocking G 1 m :=
  lowerFrom obstruction m

end Lax278242Proofs
