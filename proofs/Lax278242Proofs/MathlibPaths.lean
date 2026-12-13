import Lax278242.Treewidth
import Lax278242Proofs.Main

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set Lax278242

theorem inducedLink (a : (G.induce A).Connected) : ConnectedIn G A := by
  intro x hx y hy
  obtain ⟨p⟩ := a.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  let f := fun i => (p.getVert i).val
  have st : Steps G f 0 p.length := fun i _ h => p.adj_getVert_succ h
  have h := walkL st (show Inside A f 0 p.length from
    fun i _ _ => (p.getVert i).property) (Nat.zero_le _)
  simpa only [f,p.getVert_zero,p.getVert_length] using h

theorem linkInduced (con : ConnectedIn G A) (a : x ∈ A) : (G.induce A).Connected := by
  let inst : Nonempty A := ⟨⟨x,a⟩⟩
  apply SimpleGraph.Connected.mk
  intro u v
  have h := con u u.property v v.property
  have q : ∀ hv : v.val ∈ A, (G.induce A).Reachable u ⟨v.val,hv⟩ := by
    apply h.2.2 (fun t => ∀ h : t ∈ A, (G.induce A).Reachable u ⟨t,h⟩)
    · exact fun _ => SimpleGraph.Reachable.refl _
    · intro i ai j aj e hh _
      exact (hh ai).trans (SimpleGraph.Adj.reachable (G := G.induce A)
        (show (G.induce A).Adj ⟨i,ai⟩ ⟨j,aj⟩ from e))
  exact q v.property

end Lax278242Proofs
