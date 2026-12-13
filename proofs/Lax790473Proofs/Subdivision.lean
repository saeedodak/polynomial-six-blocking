import Lax790473Proofs.Refine
import Mathlib.Data.Finite.Sum

open Lax790473.Graphs Lax790473.Sphere Lax790473.Transversal
open Set
namespace Lax790473Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] {face : F → Set W}
namespace Mesh

variable (T : Triangulation W E F)
open Sum

def nearG (u : W ⊕ F) := graph (dual (redge T) (rface T)) {e | u ∈ redge T e}

theorem connectLocal (u : W ⊕ F) {a b : Corner T} (au : u ∈ rface T a)
    (bu : u ∈ rface T b) (h : a.i = b.i) :
    Link (nearG T u) (star (rface T) u) a b := by
  by_cases eq : a = b
  · subst b; exact reflL _ au
  refine edgeL au bu ?_
  have adj : ∀ c : Corner T, c.i = a.i → c.x ≠ a.x → c.x ≠ b.x →
      u ∈ redge T (inr c) → (nearG T u).Adj a b := by
    intro c i j k e
    exact ⟨eq,inr c,e,(newDual T _ _).mpr ⟨i,j⟩,(newDual T _ _).mpr ⟨i.trans h,k⟩⟩
  cases u with
  | inl x =>
    obtain ⟨p,q⟩ := (oldFace T x a).mp au
    exact adj ⟨a.i,x,p⟩ rfl q ((oldFace T x b).mp bu).2 (.inr rfl)
  | inr i =>
    have ex : ¬ T.face a.i ⊆ {a.x,b.x} := by
      intro sub
      have n := ncard_mono sub
      rw [T.triples] at n
      have := ncard_insert_le a.x {b.x}
      rw [ncard_singleton] at this
      omega
    obtain ⟨x,hx,n⟩ := not_subset.mp ex
    exact adj ⟨a.i,x,hx⟩ rfl (fun e => n (.inl e)) (fun e => n (.inr e))
      (.inl (congrArg inr ((newFace T _ a).mp au)))

theorem plainNew (u : W ⊕ F) : ConnectedIn (nearG T u) (star (rface T) u) := by
  intro a au b bu
  cases u with
  | inr i =>
    exact connectLocal T _ au bu (((newFace T i a).mp au).symm.trans ((newFace T i b).mp bu))
  | inl x =>
    have ha := ((oldFace T _ _).mp au).1
    have hb := ((oldFace T _ _).mp bu).1
    have path := T.around x ∅ (by simp) _ ha _ hb
    let A := star (rface T) (inl x)
    let G := nearG T (inl x)
    have all : ∀ c : Corner T, c.i = b.i → c ∈ A → Link G A a c := by
      apply path.2.2 (fun i => ∀ c : Corner T, c.i = i → c ∈ A → Link G A a c)
      · exact fun _ h k => connectLocal T _ au k h.symm
      rintro i _ j _ ⟨ne,e,⟨xe,_⟩,ei,ej⟩ prev c eq hc
      obtain ⟨l,hl,el,_⟩ := oldSide T ei
      obtain ⟨r,hr,er,_⟩ := oldSide T ej
      have edge : inl x ∈ redge T (inl e) := mem_image_of_mem _ xe
      have ll := prev l hl (el edge)
      have lr : Link G A l r := edgeL (el edge) (er edge)
        ⟨fun h => ne (hl.symm.trans ((congrArg Corner.i h).trans hr)),inl e,edge,el,er⟩
      exact transL ll (transL lr (connectLocal T _ (er edge) hc (hr.trans eq.symm)))
    exact all b rfl bu

theorem oldAdj {x y : W} (e : (graph T.edge univ).Adj x y) :
    (graph (redge T) univ).Adj (inl x) (inl y) := by
  obtain ⟨ne,o,_,h,k⟩ := e
  exact ⟨fun q => ne (inl.inj q),inl o,trivial,mem_image_of_mem inl h,mem_image_of_mem inl k⟩

theorem midAdj {x : W} {i : F} (h : x ∈ T.face i) :
    (graph (redge T) univ).Adj (inl x) (inr i) :=
  ⟨by simp,inr ⟨i,x,h⟩,trivial,.inr rfl,.inl rfl⟩

theorem meshConn : ConnectedIn (graph (redge T) univ) univ := by
  obtain ⟨r⟩ := T.vertex
  let G := graph (redge T) univ
  have old : ∀ x : W, Link G univ (inl r) (inl x) := by
    intro x
    exact (T.connected r trivial x trivial).2.2 (fun y => Link G univ (inl r) (inl y))
      (reflL G trivial) (fun _ _ _ _ e h => transL h (edgeL trivial trivial (oldAdj T e)))
  have all : ∀ u, Link G univ (inl r) u := by
    rintro (x|i)
    · exact old x
    obtain ⟨x,h⟩ := (ncard_pos).mp (show 0 < (T.face i).ncard by rw [T.triples]; decide)
    exact transL (old x) (edgeL trivial trivial (midAdj T h))
  exact fun x _ y _ => transL (symL (all x)) (all y)

theorem otherCorners {x : W} {i : F} (a : x ∈ T.face i) :
    ∃ b c : Corner T, b.i = i ∧ c.i = i ∧ b.x ≠ x ∧ c.x ≠ x ∧ b ≠ c := by
  obtain ⟨u,v,n,h⟩ := ncard_eq_two.mp (show (T.face i \ {x}).ncard = 2 by
    rw [ncard_sdiff_singleton_of_mem a,T.triples])
  have u' : u ∈ T.face i \ {x} := by rw [h];simp
  have v' : v ∈ T.face i \ {x} := by rw [h];simp
  exact ⟨⟨i,u,u'.1⟩,⟨i,v,v'.1⟩,rfl,rfl,u'.2,v'.2,fun e => n (congrArg Corner.x e)⟩

def refineAll : Triangulation (W ⊕ F) (E ⊕ Corner T) (Corner T) where
  edge := redge T
  face := rface T
  distinctEdges := edgeInj T
  distinctFaces := faceInj T
  vertex := T.vertex.elim fun x => ⟨inl x⟩
  pairs := pairNew T
  triples := threeNew T
  sides := sideNew T
  two := twoNew T
  incident := by
    rintro (x|i)
    · obtain ⟨i,h⟩ := T.incident x
      obtain ⟨a,_,e,_,ne,_⟩ := otherCorners T h
      exact ⟨a,(oldFace T _ a).mpr ⟨e.symm ▸ h,Ne.symm ne⟩⟩
    obtain ⟨x,h⟩ := (ncard_pos).mp (show 0 < (T.face i).ncard by rw [T.triples]; decide)
    exact ⟨⟨i,x,h⟩,(newFace T _ _).mpr rfl⟩
  around := robust (edgeInj T) (pairNew T) (threeNew T) (sideNew T) (twoNew T) (plainNew T)
  connected := meshConn T
  euler := by rw [Nat.card_sum,Nat.card_sum]; have := T.euler; omega

end Mesh
end Lax790473Proofs
