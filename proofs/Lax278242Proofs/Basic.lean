import Lax278242.Graphs

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

theorem reflL (G : SimpleGraph V) (hx : x ∈ A) : Link G A x x :=
  ⟨hx, hx, fun _ h _ => h⟩

theorem symL (h : Link G A x y) : Link G A y x := by
  refine ⟨h.2.1, h.1, fun P py st => ?_⟩
  by_contra hn
  exact h.2.2 (fun z => ¬ P z) hn
    (fun a ha b hb e na pb => na (st b hb a ha e.symm pb)) py

theorem transL (h : Link G A x y) (g : Link G A y z) : Link G A x z :=
  ⟨h.1, g.2.1, fun P p st => g.2.2 P (h.2.2 P p st) st⟩

theorem edgeL (hx : x ∈ A) (hy : y ∈ A) (e : G.Adj x y) : Link G A x y :=
  ⟨hx, hy, fun _ p st => st x hx y hy e p⟩

theorem monoL (h : Link G A x y) (s : A ⊆ B) : Link G B x y :=
  ⟨s h.1, s h.2.1, fun P p st => h.2.2 P p
    (fun a ha b hb => st a (s ha) b (s hb))⟩

def comp (G : SimpleGraph V) (A : Set V) (x : V) := {y | Link G A x y}

theorem eqComp (h : Link G A x y) : comp G A x = comp G A y :=
  Set.ext fun _ => ⟨transL (symL h), transL h⟩

theorem compSub (G : SimpleGraph V) (A : Set V) (x : V) : comp G A x ⊆ A :=
  fun _ h => h.2.1

theorem connComp (G : SimpleGraph V) (A : Set V) (x : V) : ConnectedIn G (comp G A x) := by
  intro a ha b hb
  have aux : ∀ t, Link G A x t → Link G (comp G A x) x t := by
    intro t ht
    have hh : x ∈ comp G A x := reflL G ht.1
    refine (ht.2.2 (fun i => Link G (comp G A x) x i) (reflL G hh) ?_)
    intro i hi j hj e h
    exact transL h (edgeL h.2.1 (transL (show Link G A x i from h.2.1) (edgeL hi hj e)) e)
  exact transL (symL (aux a ha)) (aux b hb)

theorem subSteps (st : Steps G v l u) {i j} (a : l ≤ i) (b : j ≤ u) : Steps G v i j :=
  fun t h k => st t (by omega) (by omega)

theorem subIn (h : Inside A v l u) {i j} (a : l ≤ i) (b : j ≤ u) : Inside A v i j :=
  fun t e f => h t (by omega) (by omega)

theorem subClean {p : V → Set V} (h : Clean p v l u) {i j} (a : l ≤ i) (b : j ≤ u) :
    Clean p v i j := fun s t e f g => h s t (by omega) f (by omega)

theorem walkL (st : Steps G v l u) (va : Inside A v l u) (lu : l ≤ u) :
    Link G A (v l) (v u) := by
  induction u, lu using Nat.le_induction with
  | base => exact reflL G (va _ le_rfl le_rfl)
  | succ i hi ih =>
    exact transL (ih (subSteps st le_rfl (by omega)) (subIn va le_rfl (by omega)))
      (edgeL (va _ hi (by omega)) (va _ (by omega) le_rfl) (st _ hi (by omega)))

def Slow (G : SimpleGraph V) (A : Set V) (f : V → ℕ) :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ A → G.Adj x y → f x ≤ f y + 1

theorem slope {f : V → ℕ} (hf : Slow G A f) (st : Steps G v l u)
    (va : Inside A v l u) (lu : l ≤ u) :
    f (v u) + l ≤ f (v l) + u ∧ f (v l) + l ≤ f (v u) + u := by
  induction u, lu using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ i hi ih =>
    obtain ⟨a,b⟩ := ih (subSteps st le_rfl (by omega)) (subIn va le_rfl (by omega))
    have c := hf (va _ hi (by omega)) (va _ (by omega) le_rfl) (st _ hi (by omega))
    have d := hf (va _ (by omega) le_rfl) (va _ hi (by omega)) (st _ hi (by omega)).symm
    omega

theorem nearby {f : V → ℕ} (hf : Slow G A f) (st : Steps G v l u)
    (va : Inside A v l u) (hu : u ≤ l+7) {i j}
    (hi : l ≤ i) (hi' : i ≤ u) (hj : l ≤ j) (hj' : j ≤ u) :
    f (v i) ≤ f (v j) + 7 := by
  rcases Nat.le_total i j with ij|ji
  · have := slope hf (subSteps st hi hj') (subIn va hi hj') ij
    omega
  · have := slope hf (subSteps st hj hi') (subIn va hj hi') ji
    omega

end Lax278242Proofs
