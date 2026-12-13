import Lax420267Proofs.Cut

/-! One round, with bounds on both closures and the next prescribed sets. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Geometry Lax420267Proofs.Separators
  Lax420267Proofs.Transversal Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


def limit (t Δ : ℕ) := 1500*t*((Δ+1)^4)^2
def small (t Δ : ℕ) := 14 * limit t Δ
def large (t Δ : ℕ) := 16 * small t Δ * (Δ+1)^4

variable {g : V → ℕ}

structure Round (G : SimpleGraph V) (A W : Set V) (g : V → ℕ) (a t Δ : ℕ)
    (Y X : Set V) : Prop where
  ya : Y ⊆ A
  xa : X ⊆ A \ Y
  cover : W ⊆ Y ∪ X
  outer : ∀ z ∈ W, a < g z → z ∈ Y
  inner : ∀ z ∈ nb G A Y 4, g z ≤ a → z ∈ Y ∪ X
  sy : Separated G A Y
  sx : Separated G (A \ Y) X
  ys : Y.ncard ≤ small t Δ
  xs : X.ncard ≤ large t Δ
  far : ∀ z ∈ Y, 0 < g z
  near : ∀ z ∈ X, g z ≤ 2*a
  child : ∀ z ∈ A \ (Y ∪ X),
    (nb G A (Y ∪ X) 4 ∩ comp G (A \ (Y ∪ X)) z).ncard ≤ limit t Δ

lemma nextSize {T : Set V} (deg : DegreeAtMost G Δ) (f : Fence G A K L)
    (sz : L.ncard ≤ 15*t) (dis : ∀ x ∈ K, x ∉ P)
    (hY : Closed G A S Y) (sy : S ⊆ P)
    (hX : Closed G (A \ Y) T X) (sx : T ⊆ P ∪ nb G A Y 4)
    (hd : 0 < Δ) :
    (nb G A (Y ∪ X) 4 ∩ K).ncard ≤ limit t Δ := by
  let q := (Δ+1)^4
  have pq : 16 ≤ q := Nat.pow_le_pow_left (show 2 ≤ Δ+1 by omega) 4
  have st : S ∩ K = ∅ := eq_empty_of_forall_notMem fun z h => dis z h.2 (sy h.1)
  have byk : (Y ∩ K).ncard ≤ 180*t := by
    have := hY.localSize f
    rw [st,ncard_empty] at this
    omega
  have f' : Fence G (A \ Y) (K \ Y) L := by
    intro i hi j hj e
    exact (f i hi.1 j hj.1 e).imp_left fun a => ⟨a,hj.2⟩
  have btk : (T ∩ (K \ Y)).ncard ≤ 195*t*q := by
    have sub : T ∩ (K \ Y) ⊆ nb G A Y 4 ∩ K := fun z h =>
      ⟨(sx h.1).resolve_left (dis z h.2.1),h.2.1⟩
    exact (ncard_mono sub).trans ((nbBound f deg _).trans (Nat.mul_le_mul_right q (by omega)))
  have bxk : (X ∩ K).ncard ≤ 1365*(t*q) + 180*t := by
    have xsub : X ∩ K ⊆ X ∩ (K \ Y) := fun z h => ⟨h.1,h.2,(hX.good.2.1 h.1).2⟩
    have := ncard_mono xsub
    have := hX.localSize f'
    rw [Nat.mul_assoc] at btk
    omega
  have sum : ((Y ∪ X) ∩ K).ncard ≤ (Y ∩ K).ncard + (X ∩ K).ncard :=
    (ncard_mono (show (Y ∪ X) ∩ K ⊆ (Y ∩ K) ∪ (X ∩ K) from
      fun _ h => h.1.imp (fun a => ⟨a,h.2⟩) (fun b => ⟨b,h.2⟩))).trans (ncard_union_le _ _)
  have tq := Nat.mul_le_mul_left t pq
  unfold limit
  rw [pow_two,← Nat.mul_assoc]
  refine (nbBound f deg _).trans (Nat.mul_le_mul_right q ?_)
  rw [Nat.mul_assoc]
  change _ ≤ 1500*(t*q)
  omega

theorem makeRound (bal : Balanced G U t) (ht : 0 < t) (au : A ⊆ U) (wa : W ⊆ A)
    (sz : W.ncard ≤ limit t Δ) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (lay : Layering G g) {b : ℕ} (num : large t Δ ≤ 2^b) (ba : 15+b*7 ≤ 2*a) :
    ∃ Y X, Round G A W g a t Δ Y X := by
  obtain ⟨P,wp,pa,ps,_,cut⟩ := prescribe bal ht au wa
  let S := {z | z ∈ P ∧ a < g z}
  let T' := fun Y : Set V => {z | z ∈ (P ∪ nb G A Y 4) ∧ g z ≤ a ∧ z ∉ Y}
  have sp : S ⊆ P := fun _ h => h.1
  obtain ⟨Y,hy⟩ := close G (sp.trans pa)
  let T := T' Y
  have ta : T ⊆ A \ Y := fun z h => ⟨h.1.elim (fun p => pa p)
    (fun c => nbSub G A Y 4 c), h.2.2⟩
  obtain ⟨X,hx⟩ := close G ta
  have tp : T ⊆ P ∪ nb G A Y 4 := fun _ h => h.1
  have get : ∀ z ∈ P ∪ nb G A Y 4, g z ≤ a → z ∈ Y ∪ X :=
    fun z h m => or_iff_not_imp_left.mpr fun n => hx.good.1 ⟨h,m,n⟩
  have cover : P ⊆ Y ∪ X := by
    intro z h
    rcases Nat.lt_or_ge a (g z) with hi|lo
    · exact .inl (hy.good.1 ⟨h,hi⟩)
    exact get z (.inl h) lo
  have sy := ncard_mono sp
  have ys : Y.ncard ≤ small t Δ := by
    have := hy.size
    unfold small
    omega
  have sl : small t Δ ≤ small t Δ * (Δ+1)^4 := Nat.le_mul_of_pos_right _ (by positivity)
  have ts : 7*T.ncard ≤ large t Δ := by
    have tt := (ncard_mono tp).trans (ncard_union_le _ _)
    have nn := (nbSize deg A Y 4).trans (Nat.mul_le_mul_right _ ys)
    have pl : P.ncard ≤ small t Δ := by unfold small; omega
    unfold large; rw [Nat.mul_assoc]; omega
  have smallBig : small t Δ ≤ large t Δ := by unfold large; rw [Nat.mul_assoc]; omega
  refine ⟨Y,X,hy.good.2.1,hx.good.2.1,wp.trans cover,
    fun z h c => hy.good.1 ⟨wp h,c⟩,fun z h c => get z (.inr h) c,
    hy.sep,hx.sep,ys,hx.size.trans ts,?_,?_,?_⟩
  · intro z hz
    have h := hy.spread (f := fun i => a+1-g i)
      (fun _ _ _ _ e => by dsimp; have := lay e.symm; omega)
      (fun _ h => Nat.sub_eq_zero_of_le h.2) hz (b := b) (by have := ncard_mono hy.good.1; omega)
    omega
  · intro z hz
    have h := hx.spread (f := fun i => g i-a)
      (fun _ _ _ _ e => by dsimp; have := lay e; omega)
      (fun _ h => Nat.sub_eq_zero_of_le h.2.1) hz (b := b) (by omega)
    omega
  intro z hz
  obtain ⟨K,L,zk,ks,lp,ls,f⟩ := cut z ⟨hz.1,fun p => hz.2 (cover p)⟩
  have sub : comp G (A \ (Y ∪ X)) z ⊆ K := fun i hi =>
    stay f zk (monoL hi (fun j hj => ⟨hj.1,fun l => hj.2 (cover (lp l))⟩))
  exact (ncard_mono (show nb G A (Y ∪ X) 4 ∩ comp G (A \ (Y ∪ X)) z ⊆
    nb G A (Y ∪ X) 4 ∩ K from fun i h => ⟨h.1,sub h.2⟩)).trans
    (nextSize deg f ls (fun i h => (ks h).2) hy sp hx tp hd)
end Lax420267Proofs.PolynomialSix
