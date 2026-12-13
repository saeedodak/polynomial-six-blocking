import Lax790473Proofs.Helly

open Lax790473.Graphs Lax790473.Sphere Lax790473.Transversal
open Set
namespace Lax790473Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] (T : Triangulation W E F)
    (b : Breadth T.edge univ)

def shadow (x : W) := {i | ∃ y ∈ T.face i, b.Anc x y}
def cotree := graph (dual T.edge T.face) b.usedᶜ

theorem starShadow {i : F} (h : x ∈ T.face i) : i ∈ shadow T b x := ⟨x,h,.self⟩

theorem shadowSub (nr : y ≠ b.root) (py : b.p y = x) : shadow T b y ⊆ shadow T b x := by
  rintro i ⟨z,a,d⟩
  refine ⟨z,a,?_⟩
  clear a
  induction d with
  | self => exact .child nr (py.symm ▸ Breadth.Anc.self)
  | child n _ ih => exact .child n ih

theorem edgeFace (e : E) : ∃ i, T.edge e ⊆ T.face i := by
  obtain ⟨i,h⟩ := (ncard_pos).mp (show 0 < (dual T.edge T.face e).ncard by rw [T.two]; decide)
  exact ⟨i,h⟩

/-- Around a primal vertex omit the edge to its parent. Replace each missing
dual step across a child edge by a walk through the shadow of the child. -/
theorem starLinks (x : W)
    (ih : ∀ y, b.h x < b.h y → ConnectedIn (cotree T b) (shadow T b y))
    {i j : F} (a : x ∈ T.face i) (c : x ∈ T.face j) :
    Link (cotree T b) (shadow T b x) i j := by
  let O := {e | x ≠ b.root ∧ e = b.pick x}
  have os : O.ncard ≤ 1 := (ncard_le_one).mpr fun _ e _ f => e.2.trans f.2.symm
  have h := T.around x O os i a j c
  apply h.2.2 (fun t => Link (cotree T b) (shadow T b x) i t)
    (reflL _ (starShadow T b a))
  rintro u hu v hv ⟨ne,e,⟨xe,eo⟩,eu,ev⟩ now
  apply transL now
  by_cases used : e ∈ b.used
  · obtain ⟨y,hy,rfl⟩ := used
    have pair := (b.tree y hy.2).2
    rw [pair] at xe
    have p : b.p y = x := by
      rcases xe with h|h
      · subst x; exact False.elim (eo ⟨hy.2,rfl⟩)
      exact Eq.symm h
    have high := b.down y hy.2
    rw [p] at high
    have ye : y ∈ T.edge (b.pick y) := by rw [pair]; exact mem_insert _ _
    exact monoL (ih y (by omega) _ (starShadow T b (eu ye)) _
      (starShadow T b (ev ye))) (shadowSub T b hy.2 p)
  · exact edgeL (starShadow T b hu) (starShadow T b hv) ⟨ne,e,used,eu,ev⟩

theorem shadowConn (x : W) : ConnectedIn (cotree T b) (shadow T b x) := by
  classical
  by_contra hn
  let bad := {y | ¬ConnectedIn (cotree T b) (shadow T b y)}
  obtain ⟨y,hy,mx⟩ := exists_max_image bad b.h (toFinite _) ⟨x,hn⟩
  have ih : ∀ z, b.h y < b.h z → ConnectedIn (cotree T b) (shadow T b z) :=
    fun z h => by by_contra k; exact Nat.not_le_of_lt h (mx z k)
  obtain ⟨s,hs⟩ := T.incident y
  have all : ∀ z, b.Anc y z → ∀ i, z ∈ T.face i → Link (cotree T b) (shadow T b y) s i := by
    intro z anc
    induction anc with
    | self => exact fun _ a => starLinks T b y ih hs a
    | @child z nr anc prev =>
      intro i zi
      obtain ⟨j,hj⟩ := edgeFace T (b.pick z)
      rw [(b.tree z nr).2] at hj
      have jz : z ∈ T.face j := hj (mem_insert _ _)
      have jp : b.p z ∈ T.face j := hj (mem_insert_of_mem _ rfl)
      have high := b.down z nr
      have := b.upper anc
      have sub : shadow T b z ⊆ shadow T b y := by
        rintro t ⟨v,a,g⟩
        refine ⟨v,a,?_⟩
        clear a
        induction g with
        | self => exact .child nr anc
        | child n _ step => exact .child n step
      exact transL (prev j jp) (monoL (ih z (by omega) j (starShadow T b jz)
        i (starShadow T b zi)) sub)
  apply hy
  rintro i ⟨u,a,c⟩ j ⟨v,d,e⟩
  exact transL (symL (all u c i a)) (all v e j d)

theorem cotreeCon : ConnectedIn (cotree T b) univ := by
  have eq : shadow T b b.root = univ := by
    apply eq_univ_of_forall
    intro i
    obtain ⟨x,a⟩ := (ncard_pos).mp (show 0 < (T.face i).ncard by rw [T.triples]; decide)
    exact ⟨x,a,b.rootAnc x⟩
  rw [← eq]
  exact shadowConn T b _

theorem cotreeHelly {H : Set (Set F)} (fam : Family (cotree T b) univ H) :
    ∃ i, ∀ X ∈ H, i ∈ X := by
  obtain ⟨x⟩ := T.vertex
  obtain ⟨i,a⟩ := T.incident x
  obtain ⟨y,z,w,ne,_,_,eq⟩ := ncard_eq_three.mp (T.triples i)
  obtain ⟨e,_⟩ := T.sides i y z (by rw [eq]; simp) (by rw [eq]; simp) ne
  let inst : Nonempty E := ⟨e⟩
  obtain ⟨c⟩ := breadth i T.two (cotreeCon T b)
  have size := ncard_add_ncard_compl b.used
  have := b.size
  have := c.size
  have := T.euler
  have tree : c.used = b.usedᶜ := eq_of_subset_of_ncard_le c.sub (by omega)
  exact c.helly tree fam

end Lax790473Proofs
