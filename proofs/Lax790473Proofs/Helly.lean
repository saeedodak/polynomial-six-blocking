import Lax790473Proofs.Breadth

open Lax790473.Graphs Lax790473.Sphere Lax790473.Transversal
open Set
namespace Lax790473Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

namespace Breadth
variable (b : Breadth edge U)

inductive Anc (b : Breadth edge U) (x : W) : W → Prop
  | self : Anc b x x
  | child {y : W} : y ≠ b.root → Anc b x (b.p y) → Anc b x y

theorem upper (a : b.Anc x y) : b.h x ≤ b.h y := by
  induction a with
  | self => exact Nat.le_refl _
  | @child z nr _ ih => have := b.down z nr; omega

theorem common (a : b.Anc x z) (c : b.Anc y z) (eq : b.h x = b.h y) : x = y := by
  induction a with
  | self =>
    cases c with
    | self => rfl
    | child nr h => have := b.upper h; have := b.down _ nr; omega
  | @child t nr h ih =>
    cases c with
    | self => have := b.upper h; have := b.down _ nr; omega
    | child _ f => exact ih f

theorem rootAnc (x : W) : b.Anc b.root x := by
  induction n : b.h x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : x = b.root
    · rw [h]; exact .self
    have := b.down x h
    exact .child h (ih _ (by omega : b.h (b.p x) < _) _ rfl)

theorem stepUp (a : b.Anc x y) (ne : y ≠ x) : b.Anc x (b.p y) := by
  cases a with
  | self => exact False.elim (ne rfl)
  | child _ f => exact f

theorem initial {A : Set W} (tree : b.used = U)
    (con : ConnectedIn (graph edge U) A) (hx : x ∈ A)
    (lo : ∀ i ∈ A, b.h x ≤ b.h i) (hy : y ∈ A) :
    b.Anc x y ∧ ∀ z, b.Anc z y → b.h x ≤ b.h z → z ∈ A := by
  apply (con _ hx _ hy).2.2 (fun t =>
    b.Anc x t ∧ ∀ z, b.Anc z t → b.h x ≤ b.h z → z ∈ A)
  · refine ⟨.self,fun z a h => ?_⟩
    have := b.common a .self (Nat.le_antisymm (b.upper a) h)
    exact this.symm ▸ hx
  rintro i hi j hj ⟨ne,e,u,ie,je⟩ ⟨a,c⟩
  rcases b.picked (tree.symm ▸ u) ie je ne with ⟨p,h⟩|⟨p,h⟩
  · have nr : i ≠ b.root := fun k => by rw [k,b.low] at h; omega
    have nx : i ≠ x := by intro k; have := lo j hj; rw [k] at h; omega
    exact ⟨p ▸ b.stepUp a nx,fun z t v => c z (.child nr (p.symm ▸ t)) v⟩
  · have nr : j ≠ b.root := fun k => by rw [k,b.low] at h; omega
    refine ⟨.child nr (p.symm ▸ a),?_⟩
    intro z t v
    by_cases e : j = z
    · exact e ▸ hj
    exact c z (p ▸ b.stepUp t e) v

theorem helly [Finite W] (tree : b.used = U) {F : Set (Set W)}
    (family : Family (graph edge U) univ F) : ∃ x, ∀ X ∈ F, x ∈ X := by
  by_cases ne : F.Nonempty
  · let heads := {x | ∃ X ∈ F, x ∈ X ∧ ∀ y ∈ X, b.h x ≤ b.h y}
    have minAt : ∀ X ∈ F, ∃ x ∈ X, ∀ y ∈ X, b.h x ≤ b.h y := by
      intro X a
      obtain ⟨y,h,_⟩ := family.2 _ a _ a
      exact exists_min_image X b.h (toFinite _) ⟨y,h⟩
    have nh : heads.Nonempty := by
      obtain ⟨X,a⟩ := ne
      obtain ⟨x,h,g⟩ := minAt _ a
      exact ⟨x,X,a,h,g⟩
    obtain ⟨x,⟨X,hx,ax,lx⟩,high⟩ := exists_max_image heads b.h (toFinite _) nh
    refine ⟨x,?_⟩
    intro Y hy
    obtain ⟨y,ay,ly⟩ := minAt _ hy
    obtain ⟨z,zx,zy⟩ := family.2 X hx Y hy
    exact (b.initial tree (family.1 _ hy).2 ay ly zy).2 x
      (b.initial tree (family.1 _ hx).2 ax lx zx).1 (high y ⟨Y,hy,ay,ly⟩)
  exact ⟨b.root,fun X a => False.elim (ne ⟨X,a⟩)⟩

end Breadth
end Lax790473Proofs
