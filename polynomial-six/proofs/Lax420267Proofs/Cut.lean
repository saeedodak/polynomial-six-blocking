import Lax420267Proofs.Local

/-! Recursive separators with bounded boundary and radius-four neighbourhoods. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Geometry Lax420267Proofs.Separators
  Lax420267Proofs.Transversal Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


/-- Small sets of prescribed vertices can be extended so that each remaining
component is enclosed by a boundary of at most 15t vertices. -/
def Cut (G : SimpleGraph V) (A P : Set V) (t : ℕ) : Prop :=
  ∀ x ∈ A \ P, ∃ K L, x ∈ K ∧ K ⊆ A \ P ∧ L ⊆ P ∧ L.ncard ≤ 15*t ∧ Fence G A K L

lemma extendCut {R Q : Set V} (side : Sides G A L R)
    (_pa : P ⊆ L) (qa : Q ⊆ R) (both : L ∩ R ⊆ P) (h : Cut G L P t)
    (xl : x ∈ L) (nx : x ∉ P) :
    ∃ K B, x ∈ K ∧ K ⊆ A \ (P ∪ Q) ∧ B ⊆ P ∪ Q ∧ B.ncard ≤ 15*t ∧ Fence G A K B := by
  obtain ⟨K,B,hx,sub,bp,card,f⟩ := h x ⟨xl,nx⟩
  have la : L ⊆ A := side.1 ▸ subset_union_left
  have out : ∀ i ∈ K, i ∉ R := fun i hi r => (sub hi).2 (both ⟨(sub hi).1,r⟩)
  refine ⟨K,B,hx,fun i hi => ⟨la (sub hi).1,fun v =>
    v.elim (sub hi).2 (fun a => out i hi (qa a))⟩,
    bp.trans subset_union_left,card,?_⟩
  intro i hi j hj e
  have h := (side.2 i (la (sub hi).1) j hj e).resolve_right (fun b => out _ hi b.1)
  exact f i hi j h.2 e

theorem prescribe (bal : Balanced G U t) (ht : 0 < t) (au : A ⊆ U) (wa : W ⊆ A) :
    ∃ P, W ⊆ P ∧ P ⊆ A ∧ P.ncard ≤ 2*W.ncard ∧
      (5*t ≤ W.ncard → P.ncard+4*t ≤ 2*W.ncard) ∧ Cut G A P t := by
  induction n : A.ncard using Nat.strong_induction_on generalizing A W with
  | h n ih =>
    by_cases small : W.ncard < 15*t
    · refine ⟨W,Subset.rfl,wa,by omega,by omega,?_⟩
      intro x hx
      refine ⟨A \ W,W,hx,Subset.rfl,Subset.rfl,small.le,?_⟩
      intro i _ j hj _
      exact or_iff_not_imp_right.mpr (fun z => ⟨hj,z⟩)
    obtain ⟨L,R,s,c,bl,br⟩ := bal A au W wa (by omega)
    have sr : Sides G A R L :=
      ⟨(union_comm _ _).trans s.1,fun x a y b e => (s.2 x a y b e).symm⟩
    obtain ⟨ml,la,lt,b1,_⟩ := halfSize ht wa s.1 (by omega) c bl br
    obtain ⟨mr,ra,rt,b2,_⟩ := halfSize ht wa sr.1 (by omega)
      (by rw [inter_comm]; exact c) br bl
    obtain ⟨P,mp,pa,_,sp,cp⟩ := ih _ (lt.trans_eq n) (la.trans au) ml rfl
    obtain ⟨Q,mq,qa,_,sq,cq⟩ := ih _ (rt.trans_eq n) (ra.trans au) mr rfl
    have sz : (P ∪ Q).ncard + 4*t ≤ 2*W.ncard := by
      have := (marksSize wa s.1).2.1
      have := sp b1
      have := sq b2
      have := ncard_union_le P Q
      omega
    refine ⟨P ∪ Q,?_,union_subset (pa.trans la) (qa.trans ra),by omega,fun _ => sz,?_⟩
    · intro x hw
      by_cases r : x ∈ R
      · by_cases l : x ∈ L
        · exact .inl (mp (.inr ⟨l,r⟩))
        · exact .inr (mq (.inl ⟨hw,l⟩))
      exact .inl (mp (.inl ⟨hw,r⟩))
    intro x h
    rcases (show x ∈ L ∪ R by rw [s.1]; exact h.1) with l|r
    · exact extendCut s pa qa (fun _ z => mp (.inr z)) cp l (fun a => h.2 (.inl a))
    rw [union_comm]
    exact extendCut sr qa pa (fun _ z => mq (.inr z)) cq r (fun a => h.2 (.inr a))

/-- The closed neighbourhood is taken entirely inside the current call. -/
def nb (G : SimpleGraph V) (A S : Set V) : ℕ → Set V
  | 0 => A ∩ S
  | i+1 => nb G A S i ∪ frontier G A (nb G A S i)

lemma nbSub (G : SimpleGraph V) (A S : Set V) (i : ℕ) : nb G A S i ⊆ A := by
  induction i with
  | zero => exact inter_subset_left
  | succ i ih => exact union_subset ih (fun _ h => h.1.1)

lemma nbSize (deg : DegreeAtMost G Δ) (A S : Set V) (i : ℕ) :
    (nb G A S i).ncard ≤ S.ncard * (Δ+1)^i := by
  induction i with
  | zero => simp only [nb,pow_zero,mul_one]; exact ncard_mono inter_subset_right
  | succ i ih =>
    rw [nb,pow_succ,← Nat.mul_assoc]
    refine (ncard_union_le _ _).trans ?_
    have h := frontierSize (A := A) (B := nb G A S i) deg
    exact le_trans (by rw [Nat.mul_add,Nat.mul_one]; omega :
      (nb G A S i).ncard + (frontier G A (nb G A S i)).ncard ≤
        (nb G A S i).ncard*(Δ+1)) (Nat.mul_le_mul_right _ ih)

lemma nbSeed (G : SimpleGraph V) (hx : x ∈ A) (hs : x ∈ S) (i : ℕ) : x ∈ nb G A S i := by
  induction i with
  | zero => exact ⟨hx,hs⟩
  | succ i ih => exact .inl ih

lemma nbStep {i : ℕ} (a : x ∈ A) (e : G.Adj x y) (hy : y ∈ nb G A S i) :
    x ∈ nb G A S (i+1) :=
  or_iff_not_imp_left.mpr fun b => ⟨⟨a,b⟩,y,hy,e⟩

lemma nbLocal (f : Fence G A K L) (S : Set V) (i : ℕ) :
    nb G A S i ∩ K ⊆ nb G A ((S ∩ K) ∪ L) i := by
  induction i with
  | zero => exact fun _ h => ⟨h.1.1,.inl ⟨h.1.2,h.2⟩⟩
  | succ i ih =>
    rintro z ⟨hz,hk⟩
    rcases hz with h|⟨⟨a,_⟩,y,hy,e⟩
    · exact .inl (ih ⟨h,hk⟩)
    apply nbStep a e
    have ya := nbSub G A S i hy
    rcases f z hk y ya e with k|l
    · exact ih ⟨hy,k⟩
    exact nbSeed G ya (.inr l) i

lemma nbBound (f : Fence G A K L) (deg : DegreeAtMost G Δ) (S : Set V) :
    (nb G A S 4 ∩ K).ncard ≤ ((S ∩ K).ncard + L.ncard)*(Δ+1)^4 :=
  (ncard_mono (nbLocal f _ _)).trans
    ((nbSize deg _ _ _).trans (Nat.mul_le_mul_right _ (ncard_union_le _ _)))

lemma along {j i d : ℕ} (st : Steps G v l u) (va : Inside A v l u)
    (ji : l ≤ j) (ju : j ≤ u) (il : l ≤ i) (iu : i ≤ u)
    (h : v j ∈ S) (a : i ≤ j+d) (b : j ≤ i+d) : v i ∈ nb G A S d := by
  induction d generalizing i with
  | zero =>
    have : i = j := by omega
    subst i; exact nbSeed G (va j ji ju) h 0
  | succ d ih =>
    rcases lt_trichotomy i j with lt|eq|gt
    · exact nbStep (va i il iu) (st i il (by omega)) (ih (by omega) (by omega) (by omega) (by omega))
    · subst i; exact nbSeed G (va j ji ju) h _
    have e := st (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at e
    exact nbStep (va i il iu) e.symm (ih (by omega) (by omega) (by omega) (by omega))
end Lax420267Proofs.PolynomialSix
