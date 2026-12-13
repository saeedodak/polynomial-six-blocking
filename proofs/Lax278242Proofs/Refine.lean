import Lax278242Proofs.Circuit

open Lax278242.Graphs Lax278242.Sphere Lax278242.Transversal
open Set
namespace Lax278242Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] {face : F → Set W}
namespace Mesh

variable (T : Triangulation W E F)
open Sum

/-- Each corner of an old face indexes one new spoke and the opposite new
triangle. The common index type makes the Euler count cancel directly. -/
structure Corner (T : Triangulation W E F) where
  i : F
  x : W
  hx : x ∈ T.face i

instance : Finite (Corner T) := Finite.of_injective (fun a => (a.i,a.x))
  (by rintro ⟨i,x,h⟩ ⟨j,y,k⟩ e; simp at e; obtain ⟨rfl,rfl⟩ := e; rfl)

theorem same {a b : Corner T} (h : a.i = b.i) (g : a.x = b.x) : a = b := by
  cases a; cases b; simp_all

def redge : E ⊕ Corner T → Set (W ⊕ F)
  | inl e => inl '' T.edge e
  | inr a => {inr a.i,inl a.x}

def rface (a : Corner T) : Set (W ⊕ F) :=
  insert (inr a.i) (inl '' (T.face a.i \ {a.x}))

@[simp] theorem oldFace (x : W) (a : Corner T) :
    inl x ∈ rface T a ↔ x ∈ T.face a.i ∧ x ≠ a.x := by simp [rface]

@[simp] theorem newFace (i : F) (a : Corner T) :
    inr i ∈ rface T a ↔ i = a.i := by simp [rface]

theorem oldDual (e : E) (a : Corner T) : a ∈ dual (redge T) (rface T) (inl e) ↔
    T.edge e ⊆ T.face a.i ∧ a.x ∉ T.edge e := by
  constructor
  · intro h
    have mem : ∀ x ∈ T.edge e, x ∈ T.face a.i ∧ x ≠ a.x :=
      fun x hx => (oldFace T x a).mp (h (mem_image_of_mem inl hx))
    exact ⟨fun _ h => (mem _ h).1,fun k => (mem _ k).2 rfl⟩
  · rintro ⟨h,n⟩ _ ⟨x,b,rfl⟩
    exact (oldFace T x a).mpr ⟨h b,fun e => n (e ▸ b)⟩

theorem newDual (a b : Corner T) : b ∈ dual (redge T) (rface T) (inr a) ↔
    a.i = b.i ∧ a.x ≠ b.x := by
  constructor
  · intro h
    exact ⟨(newFace T _ _).mp (h (mem_insert _ _)),
      ((oldFace T _ _).mp (h (mem_insert_of_mem _ rfl))).2⟩
  · rintro ⟨h,n⟩
    exact insert_subset ((newFace T _ _).mpr h) (singleton_subset_iff.mpr
      ((oldFace T _ _).mpr ⟨h ▸ a.hx,n⟩))

theorem oldSide {e : E} {i : F} (h : T.edge e ⊆ T.face i) :
    ∃ a : Corner T, a.i = i ∧ a ∈ dual (redge T) (rface T) (inl e) ∧
      ∀ b : Corner T, b.i = i → b ∈ dual (redge T) (rface T) (inl e) → b = a := by
  have hh := ncard_sdiff_add_ncard_of_subset h
  rw [T.pairs,T.triples] at hh
  obtain ⟨x,eq⟩ := ncard_eq_one.mp (show (T.face i \ T.edge e).ncard = 1 by omega)
  have hx : x ∈ T.face i \ T.edge e := by rw [eq];rfl
  refine ⟨⟨i,x,hx.1⟩,rfl,(oldDual T _ _).mpr ⟨h,hx.2⟩,?_⟩
  intro b g k
  have m : b.x ∈ T.face i \ T.edge e := ⟨g ▸ b.hx,((oldDual T _ _).mp k).2⟩
  rw [eq] at m
  exact same T g m

theorem twoNew (e : E ⊕ Corner T) : (dual (redge T) (rface T) e).ncard = 2 := by
  apply ncard_eq_two.mpr
  cases e with
  | inl e =>
    obtain ⟨i,j,ne,eq⟩ := ncard_eq_two.mp (T.two e)
    have h : i ∈ dual T.edge T.face e := by rw [eq];simp
    have k : j ∈ dual T.edge T.face e := by rw [eq];simp
    obtain ⟨a,g,ha,ua⟩ := oldSide T h
    obtain ⟨b,f,hb,ub⟩ := oldSide T k
    refine ⟨a,b,fun t => ne (g.symm.trans ((congrArg Corner.i t).trans f)),?_⟩
    refine Subset.antisymm ?_ (insert_subset ha (singleton_subset_iff.mpr hb))
    intro c hc
    have h' : c.i ∈ dual T.edge T.face e := ((oldDual T _ _).mp hc).1
    rw [eq] at h'
    exact h'.elim (fun k => .inl (ua c k hc)) (fun k => .inr (ub c k hc))
  | inr a =>
    have sz : (T.face a.i \ {a.x}).ncard = 2 := by
      rw [ncard_sdiff_singleton_of_mem a.hx,T.triples]
    obtain ⟨x,y,n,g⟩ := ncard_eq_two.mp sz
    have hx : x ∈ T.face a.i \ {a.x} := by rw [g];simp
    have hy : y ∈ T.face a.i \ {a.x} := by rw [g];simp
    let b : Corner T := ⟨a.i,x,hx.1⟩
    let c : Corner T := ⟨a.i,y,hy.1⟩
    refine ⟨b,c,fun e => n (congrArg Corner.x e),?_⟩
    have bh := (newDual T a b).mpr ⟨rfl,fun e => hx.2 (Eq.symm e)⟩
    have ch := (newDual T a c).mpr ⟨rfl,fun e => hy.2 (Eq.symm e)⟩
    refine Subset.antisymm ?_ (insert_subset bh (singleton_subset_iff.mpr ch))
    intro u hu
    obtain ⟨h,v⟩ := (newDual T _ _).mp hu
    have m : u.x ∈ T.face a.i \ {a.x} := ⟨h.symm ▸ u.hx,Ne.symm v⟩
    rw [g] at m
    exact m.elim (fun k => .inl (same T h.symm k)) (fun k => .inr (same T h.symm k))

theorem sideNew (a : Corner T) (x y : W ⊕ F) (hx : x ∈ rface T a) (hy : y ∈ rface T a)
    (n : x ≠ y) : ∃ e, redge T e = {x,y} := by
  cases x <;> cases y <;> simp only [oldFace,newFace] at hx hy
  · obtain ⟨e,eq⟩ := T.sides _ _ _ hx.1 hy.1 (fun h => n (congrArg inl h))
    exact ⟨inl e,by simp [redge,eq,Set.image_insert_eq]⟩
  · exact ⟨inr ⟨a.i,_,hx.1⟩,by simp [redge,hy,pair_comm]⟩
  · exact ⟨inr ⟨a.i,_,hy.1⟩,by simp [redge,hx]⟩
  · exact False.elim (n (congrArg inr (hx.trans hy.symm)))

theorem pairNew (e : E ⊕ Corner T) : (redge T e).ncard = 2 := by
  cases e with
  | inl e => rw [redge,ncard_image_of_injective _ inl_injective,T.pairs]
  | inr a => exact ncard_pair (by simp)

theorem threeNew (a : Corner T) : (rface T a).ncard = 3 := by
  rw [rface,ncard_insert_of_notMem (by simp),ncard_image_of_injective _ inl_injective,
    ncard_sdiff_singleton_of_mem a.hx,T.triples]

theorem edgeInj : Function.Injective (redge T) := by
  rintro (e|a) (f|b) h
  · have eq : T.edge e = T.edge f := by
      ext x
      have m := Set.ext_iff.mp h (inl x)
      simpa [redge] using m
    exact congrArg inl (T.distinctEdges eq)
  · have m := Set.ext_iff.mp h (inr b.i)
    simp [redge] at m
  · have m := Set.ext_iff.mp h (inr a.i)
    simp [redge] at m
  · have m := Set.ext_iff.mp h (inr a.i)
    have l := Set.ext_iff.mp h (inl a.x)
    simp [redge] at m l
    exact congrArg inr (same T m l)

theorem faceInj : Function.Injective (rface T) := by
  intro a b h
  have i : a.i = b.i := by simpa using Set.ext_iff.mp h (inr a.i)
  apply same T i
  by_contra n
  have m := (oldFace T a.x b).mpr ⟨i ▸ a.hx,n⟩
  rw [← h] at m
  exact ((oldFace T _ _).mp m).2 rfl

end Mesh
end Lax278242Proofs
