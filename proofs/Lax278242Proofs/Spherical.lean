import Lax278242Proofs.Dual
import Lax278242Proofs.Detach
import Lax278242.Planar

open Lax278242.Graphs Lax278242.Sphere Lax278242.Transversal
open Set
namespace Lax278242Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] (T : Triangulation W E F)
    (b : Breadth T.edge univ)

variable {V : Type} {G : SimpleGraph V} (ι : V → W)
    (emb : ∀ x y, G.Adj x y → (graph T.edge univ).Adj (ι x) (ι y))

def traceFaces (X : Set V) := {i | ∃ x ∈ X, i ∈ shadow T b (ι x)}

include emb in
theorem traceConn {X : Set V} (con : ConnectedIn G X) :
    ConnectedIn (cotree T b) (traceFaces T b ι X) := by
  let A := traceFaces T b ι X
  have sm : ∀ x ∈ X, shadow T b (ι x) ⊆ A := fun x a _ h => ⟨x,a,h⟩
  rintro i ⟨x,hx,xi⟩ j ⟨y,hy,yj⟩
  have link : ∀ u ∈ X, ∀ k ∈ shadow T b (ι u), Link (cotree T b) A i k := by
    intro u hu
    apply (con _ hx _ hu).2.2 (fun t => ∀ k ∈ shadow T b (ι t), Link (cotree T b) A i k)
    · exact fun _ a => monoL (shadowConn T b _ _ xi _ a) (sm x hx)
    intro l _ m hm adj il k km
    obtain ⟨_,e,_,a,c⟩ := emb l m adj
    obtain ⟨o,h⟩ := edgeFace T e
    exact transL (il o (starShadow T b (h a))) (monoL
      (shadowConn T b _ _ (starShadow T b (h c)) _ km) (sm m hm))
  exact link _ hy _ yj

include emb in
theorem triangulated [Finite V] (inj : Function.Injective ι) :
    Layered G (b.h ∘ ι) 3 := by
  refine ⟨fun {x y} e => b.slow (emb x y e),?_⟩
  intro H fam
  have fam' : Family (cotree T b) univ (traceFaces T b ι '' H) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      exact ⟨subset_univ _,traceConn T b ι emb (fam.1 X hx).2⟩
    · rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
      obtain ⟨x,a,c⟩ := fam.2 X hx Y hy
      obtain ⟨i,i'⟩ := T.incident (ι x)
      exact ⟨i,⟨x,a,starShadow T b i'⟩,x,c,starShadow T b i'⟩
  obtain ⟨i,cap⟩ := cotreeHelly T b fam'
  refine ⟨{x | i ∈ shadow T b (ι x)},?_,?_⟩
  · intro j
    let P := fun u => {x | b.Anc (ι x) u ∧ b.h (ι x) = j}
    have small : ∀ u ∈ T.face i, (P u).ncard ≤ 1 := by
      intro u _
      exact (ncard_le_one).mpr fun _ a _ c => inj (b.common a.1 c.1 (a.2.trans c.2.symm))
    apply le_trans _ (show (T.face i).ncard * 1 ≤ 3 by rw [T.triples])
    apply coverSize _ P small
    rintro x ⟨⟨y,hy,anc⟩,eq⟩
    exact ⟨y,hy,anc,eq⟩
  · intro X h
    obtain ⟨x,hx,a⟩ := cap _ (mem_image_of_mem _ h)
    exact ⟨x,hx,a⟩

/--
---
conclusion: Lax278242.Planar.layeredThree
---
Take a breadth-first tree. Its complementary edges form a dual tree by
connectivity of the incident face cycles and Euler's formula. The faces of
the descendant subtrees give connected sets in the dual tree. A common
face contributes at most one ancestor per corner in each layer.
-/
theorem layeredThree {V : Type} [Finite V] {G : SimpleGraph V}
    (plane : Planar G) : ∃ f, Layered G f 3 := by
  obtain ⟨W,E,F,_,_,_,T,ι,inj,emb⟩ := plane
  obtain ⟨x⟩ := T.vertex
  obtain ⟨i,_⟩ := T.incident x
  obtain ⟨y,z,_,ne,_,_,eq⟩ := ncard_eq_three.mp (T.triples i)
  obtain ⟨e,_⟩ := T.sides i y z (by rw [eq]; simp) (by rw [eq]; simp) ne
  let inst : Nonempty E := ⟨e⟩
  obtain ⟨b⟩ := breadth x T.pairs T.connected
  exact ⟨_,triangulated T b ι emb inj⟩

end Lax278242Proofs
