import Lax790473Proofs.Circuit

open Lax790473.Graphs Lax790473.Sphere Set
namespace Lax790473Proofs.Mesh

abbrev Four := Fin 4
abbrev SixEdges := {s : Set Four // s ⊆ univ ∧ s.ncard = 2}

def side4 (a : SixEdges) := a.val
def face4 (i : Four) : Set Four := ({i} : Set Four)ᶜ

theorem tetraSides (i x y : Four) (_ : x ∈ face4 i) (_ : y ∈ face4 i) (h : x ≠ y) :
    ∃ e, side4 e = {x,y} := ⟨⟨{x,y},subset_univ _,ncard_pair h⟩,rfl⟩

theorem tetraPairs (e : SixEdges) : (dual side4 face4 e).ncard = 2 := by
  have eq : dual side4 face4 e = e.valᶜ := by
    ext x
    constructor
    · exact fun h k => (show x ∈ face4 x from h k) rfl
    · exact fun h y a f => h ((show y = x from f) ▸ a)
  rw [eq,ncard_compl,e.property.2,Nat.card_fin]

theorem tetraTriples (i : Four) : (face4 i).ncard = 3 := by
  rw [face4,ncard_compl,ncard_singleton,Nat.card_fin]

theorem tetraAround (x : Four) :
    ConnectedIn (graph (dual side4 face4) {e | x ∈ side4 e}) (star face4 x) := by
  intro i hi j hj
  by_cases eq : i = j
  · subst j; exact reflL _ hi
  let e : SixEdges := ⟨({i,j} : Set Four)ᶜ,subset_univ _,
    by rw [ncard_compl,ncard_pair eq,Nat.card_fin]⟩
  apply edgeL hi hj
  refine ⟨eq,e,fun h => h.elim hi hj,?_,?_⟩
  · exact fun _ a k => a (.inl k)
  · exact fun _ a k => a (.inr k)

def tetra : Triangulation Four SixEdges Four where
  edge := side4
  face := face4
  distinctEdges := fun _ _ h => Subtype.ext h
  distinctFaces := by
    intro x y eq
    by_contra hn
    have h : x ∈ face4 y := hn
    rw [← eq] at h
    exact h rfl
  vertex := ⟨0⟩
  pairs := fun e => e.property.2
  triples := tetraTriples
  sides := tetraSides
  two := tetraPairs
  incident := by
    intro x
    by_cases h : x = 0
    · subst x; exact ⟨1,show (0:Four) ≠ 1 by decide⟩
    exact ⟨0,h⟩
  around := robust (fun _ _ h => Subtype.ext h) (fun e => e.property.2)
    tetraTriples tetraSides tetraPairs tetraAround
  connected := by
    intro x a y b
    by_cases h : x = y
    · subst y; exact reflL _ a
    exact edgeL a b ⟨h,⟨{x,y},subset_univ _,ncard_pair h⟩,trivial,mem_insert _ _,
      mem_insert_of_mem _ rfl⟩
  euler := by
    have h : Nat.card SixEdges = 6 := by
      change Nat.card ↥{s : Set Four | s ⊆ univ ∧ s.ncard = 2} = 6
      rw [Nat.card_coe_set_eq,ncard_powerset_ncard (toFinite _),ncard_univ,Nat.card_fin]
      decide
    rw [h,Nat.card_fin]

end Lax790473Proofs.Mesh
