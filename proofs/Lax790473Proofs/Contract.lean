import Lax790473Proofs.Pairs

open Lax790473.Graphs
namespace Lax790473Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax790473.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

variable {q : V → Set V} {p : Set V → Set (Set V)} {M : ℕ}

def contract (G : SimpleGraph V) (A : Set V) (q : V → Set V) : SimpleGraph (Set V) where
  Adj B C := B ≠ C ∧ B ∈ q '' A ∧ C ∈ q '' A ∧ ∃ x ∈ B, ∃ y ∈ C, G.Adj x y
  symm := ⟨by
    rintro B C ⟨h,a,b,x,xb,y,yc,e⟩
    exact ⟨Ne.symm h,b,a,y,yc,x,xb,e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Finite V] in
theorem partInfo (pp : Parts G A q M) (h : B ∈ q '' A) :
    B ⊆ A ∧ B.ncard ≤ M ∧ ConnectedIn G B ∧ ∀ x ∈ B, q x = B := by
  obtain ⟨x,hx,rfl⟩ := h
  exact (pp x hx).2

theorem contractDeg (pp : Parts G A q M) (deg : DegreeAtMost G Δ) :
    DegreeAtMost (contract G A q) (M*Δ) := by
  intro B
  by_cases h : B ∈ q '' A
  · have s : {C | (contract G A q).Adj B C} ⊆ q '' (frontier G A B) := by
      rintro C ⟨ne,b,c,x,xb,y,yc,e⟩
      have hy := (partInfo pp c).2.2.2 _ yc
      have ny : y ∉ B := fun a => ne (((partInfo pp b).2.2.2 _ a).symm.trans hy)
      exact ⟨y,⟨⟨(partInfo pp c).1 yc,ny⟩,x,xb,e.symm⟩,hy⟩
    exact (ncard_mono s).trans ((ncard_image_le).trans
      ((frontierSize deg).trans (Nat.mul_le_mul_right _ (partInfo pp h).2.1)))
  have eq : {C | (contract G A q).Adj B C} = ∅ :=
    eq_empty_of_forall_notMem fun _ e => h e.2.1
  rw [eq,ncard_empty]; omega

def expand (A : Set V) (q : V → Set V) (B : Set (Set V)) := {x | x ∈ A ∧ q x ∈ B}

omit [Finite V] in
theorem expandConn (pp : Parts G A q M) {H : Set (Set V)}
    (sub : H ⊆ q '' A) (con : ConnectedIn (contract G A q) H) :
    ConnectedIn G (expand A q H) := by
  rintro x ⟨a,b⟩ y ⟨c,e⟩
  have sm : ∀ i ∈ H, i ⊆ expand A q H := by
    intro i hi u h
    obtain ⟨ia,_,_,it⟩ := partInfo pp (sub hi)
    exact ⟨ia h,(it _ h).symm ▸ hi⟩
  have hh : ∀ z ∈ q y, Link G (expand A q H) x z := by
    apply (con _ b _ e).2.2 (fun i => ∀ z ∈ i, Link G (expand A q H) x z)
    · exact fun _ h => monoL ((pp _ a).2.2.2.1 _ (pp _ a).1 _ h) (sm _ b)
    rintro i hi j hj ⟨_,_,_,u,ui,v,vj,adj⟩ ih z zj
    have link := (partInfo pp (sub hj)).2.2.1 _ vj _ zj
    exact transL (ih _ ui) (transL (edgeL (sm _ hi ui) (sm _ hj vj) adj)
      (monoL link (sm _ hj)))
  exact hh _ (pp _ c).1

theorem liftPairs (pp : Parts G A q M)
    (pq : Parts (contract G A q) (q '' A) p w)
    (bl : Blocking (contract G A q) (q '' A) p 2) :
    ∃ f, Parts G A f (w*M) ∧ Blocking G A f 2 ∧ ∀ x ∈ A, ∀ y ∈ q x, f x = f y := by
  let f := fun x => expand A q (p (q x))
  refine ⟨f,?_,?_,?_⟩
  · intro x a
    obtain ⟨h,sub,sz,con,eq⟩ := pq _ (mem_image_of_mem q a)
    refine ⟨⟨a,h⟩,fun _ b => b.1,?_,expandConn pp sub con,?_⟩
    · refine le_trans ?_ (Nat.mul_le_mul_right M sz)
      exact coverSize _ (fun i => i) (fun i hi => (partInfo pp (sub hi)).2.1)
        (fun y hy => ⟨q y,hy.2,(pp y hy.1).1⟩)
    · intro y b
      exact congrArg (expand A q) (eq _ b.2)
  · intro v l u st va cl
    apply bl (q ∘ v) l u
    · intro i a b
      have hi := va i a b.le
      have hj := va (i+1) (by omega) b
      refine ⟨?_,mem_image_of_mem q hi,mem_image_of_mem q hj,_,(pp _ hi).1,
        _,(pp _ hj).1,st i a b⟩
      exact fun e => cl i _ a (lt_add_one _) b (congrArg (fun t => expand A q (p t)) e)
    · exact fun i a b => mem_image_of_mem q (va i a b)
    · exact fun i j a b c e => cl i j a b c (congrArg (expand A q) e)
  · intro x a y b
    exact congrArg (fun t => expand A q (p t)) ((pp _ a).2.2.2.2 y b).symm

end Lax790473Proofs
