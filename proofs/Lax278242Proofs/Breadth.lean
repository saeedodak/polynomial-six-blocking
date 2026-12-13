import Lax278242.Sphere
import Lax278242Proofs.Basic
import Mathlib.Data.Set.Finite.Lemmas

open Lax278242.Graphs Lax278242.Sphere Lax278242.Transversal
open Set
namespace Lax278242Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

/-- An endpoint reachable in exactly n steps. -/
inductive Arrive (G : SimpleGraph W) (r : W) : ℕ → W → Prop
  | start : Arrive G r 0 r
  | step {n x y} : Arrive G r n x → G.Adj x y → Arrive G r (n+1) y

structure Breadth (edge : E → Set W) (U : Set E) where
  root : W
  h : W → ℕ
  p : W → W
  pick : W → E
  low : h root = 0
  slow : Layering (graph edge U) h
  down : ∀ x, x ≠ root → h x = h (p x)+1
  tree : ∀ x, x ≠ root → pick x ∈ U ∧ edge (pick x) = {x,p x}

theorem breadth [Nonempty E] (r : W) (pa : ∀ e, (edge e).ncard = 2)
    (con : ConnectedIn (graph edge U) univ) : Nonempty (Breadth edge U) := by
  classical
  let G := graph edge U
  have reach : ∀ x, ∃ n, Arrive G r n x := by
    intro x
    apply (con r trivial x trivial).2.2 (fun z => ∃ n, Arrive G r n z) ⟨0,.start⟩
    rintro a _ b _ e ⟨n,h⟩
    exact ⟨n+1,.step h e⟩
  let h := fun x => Nat.find (reach x)
  have low : h r = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (reach r) Arrive.start)
  have sl : Layering G h := fun {x y} e =>
    Nat.find_min' (reach x) (Arrive.step (Nat.find_spec (reach y)) e.symm)
  have par : ∀ x, ∃ y a, x ≠ r → h x = h y + 1 ∧ a ∈ U ∧ edge a = {x,y} := by
    intro x
    by_cases rx : x = r
    · exact ⟨r,Classical.arbitrary E,fun n => False.elim (n rx)⟩
    have pr : ∀ n z, Arrive G r n z → z ≠ r → n = h z →
        ∃ y a, h z = h y + 1 ∧ a ∈ U ∧ edge a = {z,y} := by
      intro n z w nr hn
      cases w with
      | start => exact False.elim (nr rfl)
      | @step m y _ w e =>
        have b : h y ≤ m := Nat.find_min' (reach y) w
        have c := sl e.symm
        obtain ⟨ne,a,au,ya,za⟩ := e
        have sub : ({z,y} : Set W) ⊆ edge a := insert_subset za (singleton_subset_iff.mpr ya)
        have fin := finite_of_ncard_pos (show 0 < (edge a).ncard by rw [pa]; decide)
        exact ⟨y,a,by omega,au,(eq_of_subset_of_ncard_le sub
          (by rw [pa,ncard_pair ne.symm]) fin).symm⟩
    obtain ⟨y,a,t⟩ := pr _ x (Nat.find_spec (reach x)) rx rfl
    exact ⟨y,a,fun _ => t⟩
  choose p q s using par
  exact ⟨⟨r,h,p,q,low,sl,fun x n => (s x n).1,fun x n => (s x n).2⟩⟩

namespace Breadth
variable (b : Breadth edge U)
def used (b : Breadth edge U) := b.pick '' (univ \ {b.root})

theorem sub : b.used ⊆ U := by
  rintro _ ⟨x,a,rfl⟩
  exact (b.tree x a.2).1

theorem picked {a : E} (h : a ∈ b.used) (xe : x ∈ edge a) (ye : y ∈ edge a)
    (ne : x ≠ y) : (b.p x = y ∧ b.h x = b.h y + 1) ∨
    (b.p y = x ∧ b.h y = b.h x + 1) := by
  obtain ⟨z,hz,rfl⟩ := h
  have hh := b.down z hz.2
  rw [(b.tree z hz.2).2] at xe ye
  simp only [mem_insert_iff,mem_singleton_iff] at xe ye
  rcases xe with rfl|rfl <;> rcases ye with rfl|rfl <;> simp_all

theorem size [Finite W] : b.used.ncard + 1 = Nat.card W := by
  have inj : InjOn b.pick (univ \ {b.root}) := by
    intro x a y c e
    have p := (b.tree x a.2).2
    rw [e,(b.tree y c.2).2] at p
    have hx : x ∈ ({y,b.p y} : Set W) := p.symm ▸ (mem_insert _ _)
    have hy : y ∈ ({x,b.p x} : Set W) := p ▸ (mem_insert _ _)
    simp only [mem_insert_iff,mem_singleton_iff] at hx hy
    by_contra ne
    have f := b.down x a.2; have g := b.down y c.2
    rw [← hy.resolve_left (Ne.symm ne)] at f
    rw [← hx.resolve_left ne] at g
    omega
  unfold used
  rw [inj.ncard_image]
  have h := ncard_sdiff_add_ncard_of_subset (show ({b.root} : Set W) ⊆ univ from subset_univ _)
  rwa [ncard_singleton,ncard_univ] at h

end Breadth
end Lax278242Proofs
