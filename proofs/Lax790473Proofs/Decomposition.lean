import Lax790473.Treewidth
import Lax790473Proofs.MathlibPaths

open Lax790473.Graphs
namespace Lax790473Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Lax790473 Lax790473.Transversal Lax790473.Sphere Set

def ends (G : SimpleGraph V) (e : G.edgeSet) : Set V := {x | x ∈ e.val}

theorem sizeEnds (G : SimpleGraph V) (e : G.edgeSet) : (ends G e).ncard = 2 := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := (G.mem_edgeSet).mp he
    have eq : ends G ⟨s(x,y),he⟩ = {x,y} := by
      ext z; exact Sym2.mem_iff
    rw [eq,ncard_pair h.ne]

theorem rebuild (G : SimpleGraph V) : graph (ends G) univ = G := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨ne,⟨e,he⟩,_,a,b⟩
    change x ∈ e at a
    change y ∈ e at b
    induction e using Sym2.inductionOn with
    | _ i j =>
      have h := (G.mem_edgeSet).mp he
      rcases Sym2.mem_iff.mp a with rfl|rfl <;>
        rcases Sym2.mem_iff.mp b with rfl|rfl <;> first | exact h | exact h.symm | contradiction
  · intro h
    exact ⟨h.ne,⟨s(x,y),(G.mem_edgeSet).mpr h⟩,trivial,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩

theorem treeHelly [Finite V] (tree : G.IsTree) {H : Set (Set V)} (fam : Family G univ H) :
    ∃ x, ∀ X ∈ H, x ∈ X := by
  obtain ⟨r⟩ := tree.connected.nonempty
  have con : ConnectedIn G univ := by
    intro x _ y _
    obtain ⟨p⟩ := tree.connected.preconnected x y
    have st : Steps G p.getVert 0 p.length := fun i _ h => p.adj_getVert_succ h
    have h := walkL st (show Inside univ p.getVert 0 p.length from
      fun _ _ _ => trivial) (Nat.zero_le _)
    simpa only [p.getVert_zero,p.getVert_length] using h
  by_cases ne : Nonempty G.edgeSet
  · have c : ConnectedIn (graph (ends G) univ) univ := by rwa [rebuild]
    obtain ⟨b⟩ := breadth r (sizeEnds G) c
    have sz := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
    have := b.size
    have t : b.used = univ := eq_of_subset_of_ncard_le (subset_univ _)
      (by rw [ncard_univ]; omega)
    exact b.helly t (by rwa [rebuild])
  · refine ⟨r,?_⟩
    intro X a
    obtain ⟨x,h,_⟩ := fam.2 X a X a
    exact (con _ trivial x trivial).2.2 (fun t => t ∈ X → r ∈ X) id
      (fun i _ j _ e => False.elim (ne ⟨⟨s(i,j),(G.mem_edgeSet).mpr e⟩⟩)) h

def occurs {I : Type} (B : I → Set V) (X : Set V) := {i | ∃ x ∈ X, x ∈ B i}

theorem fromBags {I : Type} [Finite I] {T : SimpleGraph I} {B : I → Set V}
    {f : V → ℕ} {k : ℕ} (lay : Layering G f) (tree : T.IsTree)
    (fib : ∀ x, (T.induce {i | x ∈ B i}).Connected)
    (edge : ∀ x y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i)
    (sz : ∀ i j, {x | x ∈ B i ∧ f x = j}.ncard ≤ k) : Layered G f k := by
  refine ⟨lay,?_⟩
  intro H fam
  have h : Family T univ (occurs B '' H) := by
    constructor
    · rintro _ ⟨X,hx,rfl⟩
      refine ⟨subset_univ _,?_⟩
      rintro i ⟨u,ux,ui⟩ j ⟨w,wx,wj⟩
      have sm : ∀ x ∈ X, {s | x ∈ B s} ⊆ occurs B X := fun x a _ c => ⟨x,a,c⟩
      have go : ∀ t, w ∈ B t → Link T (occurs B X) i t := by
        apply ((fam.1 X hx).2 u ux w wx).2.2
          (fun y => ∀ t, y ∈ B t → Link T (occurs B X) i t)
        · exact fun t a => monoL (inducedLink (fib u) i ui t a) (sm u ux)
        intro x _ y hy e p t a
        obtain ⟨s,c,d⟩ := edge _ _ e
        exact transL (p _ c) (monoL (inducedLink (fib y) s d t a) (sm y hy))
      exact go j wj
    · rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩
      obtain ⟨x,a,c⟩ := fam.2 X hx Y hy
      obtain ⟨⟨i,hi⟩⟩ := (fib x).nonempty
      exact ⟨i,⟨x,a,hi⟩,x,c,hi⟩
  obtain ⟨i,hit⟩ := treeHelly tree h
  refine ⟨B i,sz i,?_⟩
  intro X hx
  obtain ⟨x,a,c⟩ := hit _ (mem_image_of_mem _ hx)
  exact ⟨x,a,c⟩

end Lax790473Proofs
