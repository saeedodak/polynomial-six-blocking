import Lax278242Proofs.Counting
import Lax278242Proofs.Strips
import Mathlib.Tactic.Positivity

/-! Short joins with local component counts and control of the layer coordinate. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax278242 Lax278242.Graphs Lax278242.Geometry Lax278242.Separators
  Lax278242.Transversal Lax278242Proofs
namespace Lax278242Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


/-- Every edge leaving K inside A ends in L. -/
def Fence (G : SimpleGraph V) (A K L : Set V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ A, G.Adj x y → y ∈ K ∪ L

lemma stay (f : Fence G A K L) (hx : x ∈ K) (h : Link G (A \ L) x y) : y ∈ K :=
  h.2.2 (· ∈ K) hx fun i _ j hj e hi => (f i hi j hj.1 e).resolve_right hj.2

def classes (G : SimpleGraph V) (C R : Set V) := comp G C '' (C ∩ R)
def grow (G : SimpleGraph V) (D : Set V) (T : Set V) := {y | ∃ x ∈ T, Link G D x y}

lemma grow_eq {D : Set V} (cd : C ⊆ D) (hx : x ∈ C) :
    grow G D (comp G C x) = comp G D x :=
  Set.ext fun _ => ⟨fun ⟨_,h,e⟩ => transL (monoL h cd) e, fun h => ⟨x,reflL G hx,h⟩⟩

lemma regionCount {D R : Set V} (cd : C ⊆ D) (_hx : x ∈ C)
    (link : ∀ z ∈ D, z ∉ C → Link G D x z) :
    (classes G D R).ncard ≤ (classes G C R).ncard + 1 := by
  have sub : classes G D R ⊆ insert (comp G D x) (grow G D '' classes G C R) := by
    rintro _ ⟨z,⟨hz,hr⟩,rfl⟩
    by_cases h : z ∈ C
    · exact .inr ⟨_,⟨z,⟨h,hr⟩,rfl⟩,grow_eq cd h⟩
    · exact .inl (eqComp (link z hz h)).symm
  exact (ncard_mono sub).trans ((ncard_insert_le _ _).trans (Nat.add_le_add_right ncard_image_le _))

lemma noNew {D R : Set V} (cd : C ⊆ D) (h : D ∩ R ⊆ C) :
    (classes G D R).ncard ≤ (classes G C R).ncard := by
  have sub : classes G D R ⊆ grow G D '' classes G C R := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,⟨h hz,hz.2⟩,rfl⟩,grow_eq cd (h hz)⟩
  exact (ncard_mono sub).trans ncard_image_le

lemma dropCount {D R : Set V} (cd : C ⊆ D) (hx : x ∈ C) (hy : y ∈ C)
    (rx : x ∈ R) (ry : y ∈ R) (ne : ¬ Link G C x y) (xy : Link G D x y)
    (link : ∀ z ∈ D, z ∉ C → Link G D x z) :
    (classes G D R).ncard < (classes G C R).ncard := by
  have sub : classes G D R ⊆ grow G D '' classes G C R := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : z ∈ C
    · exact ⟨_,⟨z,⟨h,hz.2⟩,rfl⟩,grow_eq cd h⟩
    exact ⟨_,⟨x,⟨hx,rx⟩,rfl⟩,(grow_eq cd hx).trans (eqComp (link z hz.1 h))⟩
  refine lt_of_le_of_lt (ncard_mono sub) (lt_of_le_of_ne ncard_image_le ?_)
  intro eq
  have inj := (Set.ncard_image_iff).mp eq
  have e : comp G C x = comp G C y := inj ⟨x,⟨hx,rx⟩,rfl⟩ ⟨y,⟨hy,ry⟩,rfl⟩
    ((grow_eq cd hx).trans ((eqComp xy).trans (grow_eq cd hy).symm))
  apply ne
  change y ∈ comp G C x
  rw [e]
  exact reflL G hy

/-- Strengthening of the local closure inequality by the number of live components. -/
def Account (G : SimpleGraph V) (A S C : Set V) : Prop :=
  ∀ K L, Fence G A K L →
    (C ∩ K).ncard + 6 * (classes G C (K ∪ L)).ncard ≤
      7 * (S ∩ K).ncard + 12 * (C ∩ L).ncard

lemma initAccount (G : SimpleGraph V) (A S : Set V) : Account G A S S := by
  intro K L _
  have sub : S ∩ (K ∪ L) ⊆ (S ∩ K) ∪ (S ∩ L) :=
    fun z h => h.2.imp (fun k => ⟨h.1,k⟩) (fun l => ⟨h.1,l⟩)
  have hc : (classes G S (K ∪ L)).ncard ≤ (S ∩ K).ncard + (S ∩ L).ncard :=
    (ncard_image_le).trans ((ncard_mono sub).trans (ncard_union_le _ _))
  omega

lemma joinSize (hu : u ≤ l+7) (cl : v l ∈ C) (cu : v u ∈ C) (K : Set V) :
    ((C ∪ track v l u) ∩ K).ncard ≤ (C ∩ K).ncard + 6 := by
  let f : Fin 6 → V := fun i => v (l+1+i.val)
  have sub : (C ∪ track v l u) ∩ K ⊆ (C ∩ K) ∪ (f '' univ) := by
    rintro z ⟨h,hk⟩
    rcases h with c|⟨i,a,b,rfl⟩
    · exact .inl ⟨c,hk⟩
    by_cases il : i = l
    · subst i; exact .inl ⟨cl,hk⟩
    by_cases iu : i = u
    · subst i; exact .inl ⟨cu,hk⟩
    refine .inr ⟨⟨i-(l+1),by omega⟩,trivial,?_⟩
    exact congrArg v (show l+1+(i-(l+1)) = i by omega)
  have sz : (f '' univ).ncard ≤ 6 := (ncard_image_le).trans (by simp)
  exact (ncard_mono sub).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left sz _))

lemma endRegion (f : Fence G A K L) (st : Steps G v l u) (va : Inside A v l u)
    (free : ∀ j, l < j → j < u → v j ∉ L)
    {i : ℕ} (a : l < i) (b : i < u) (hi : v i ∈ K) :
    v l ∈ K ∪ L ∧ v u ∈ K ∪ L := by
  have ins : Inside (A \ L) v (l+1) (u-1) :=
    fun j c d => ⟨va _ (by omega) (by omega),free j (by omega) (by omega)⟩
  have left : Link G (A \ L) (v (l+1)) (v i) :=
    walkL (subSteps st (by omega) b.le) (subIn ins le_rfl (by omega)) a
  have right : Link G (A \ L) (v i) (v (u-1)) :=
    walkL (subSteps st a.le (by omega)) (subIn ins a le_rfl) (by omega)
  have e := st (u-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at e
  exact ⟨f _ (stay f hi (symL left)) _ (va l le_rfl (by omega)) (st l le_rfl (by omega)).symm,
    f _ (stay f hi right) _ (va u (by omega) le_rfl) e⟩

lemma mergeAccount (acc : Account G A S C) (st : Steps G v l u) (va : Inside A v l u)
    (lu : l ≤ u) (hu : u ≤ l+7) (cl : v l ∈ C) (cu : v u ∈ C)
    (ne : ¬ Link G C (v l) (v u)) (free : ∀ j, l < j → j < u → v j ∉ C) :
    Account G A S (C ∪ track v l u) := by
  let D := C ∪ track v l u
  have cd : C ⊆ D := subset_union_left
  have vd : Inside D v l u := fun j c d => .inr ⟨j,c,d,rfl⟩
  have link : ∀ z ∈ D, z ∉ C → Link G D (v l) z := by
    rintro z hz nz
    obtain ⟨j,c,d,rfl⟩ := hz.resolve_left nz
    exact walkL (subSteps st le_rfl d) (subIn vd le_rfl d) c
  intro K L f
  change (D ∩ K).ncard + 6 * (classes G D (K ∪ L)).ncard ≤
    7 * (S ∩ K).ncard + 12 * (D ∩ L).ncard
  have old := acc K L f
  have ck : (D ∩ K).ncard ≤ (C ∩ K).ncard + 6 := joinSize hu cl cu K
  have sub : C ∩ L ⊆ D ∩ L := fun _ h => ⟨cd h.1,h.2⟩
  have hl := ncard_mono sub
  by_cases le : D ∩ L ⊆ C
  · by_cases ke : D ∩ K ⊆ C
    · have h := noNew (G := G) (R := K ∪ L) cd (fun z hz =>
        hz.2.elim (fun k => ke ⟨hz.1,k⟩) (fun l => le ⟨hz.1,l⟩))
      have hk := ncard_mono (show D ∩ K ⊆ C ∩ K from fun _ hz => ⟨ke hz,hz.2⟩)
      omega
    obtain ⟨z,⟨hz,zk⟩,nc⟩ := Set.not_subset.mp ke
    obtain ⟨i,a,b,rfl⟩ := hz.resolve_left nc
    have la : l < i := lt_of_le_of_ne a (fun h => nc (h ▸ cl))
    have ub : i < u := lt_of_le_of_ne b (fun h => nc (h.symm ▸ cu))
    have hf : ∀ j, l < j → j < u → v j ∉ L :=
      fun j p q h => free j p q (le ⟨vd j p.le q.le,h⟩)
    obtain ⟨p,q⟩ := endRegion f st va hf la ub zk
    have h := dropCount cd cl cu p q ne (walkL st vd lu) link
    omega
  · have hh := regionCount (R := K ∪ L) cd cl link
    have lt := ncard_lt_ncard (show C ∩ L ⊂ D ∩ L from
      ⟨sub,fun h => le (h.trans inter_subset_left)⟩)
    omega


structure Closed (G : SimpleGraph V) (A S C : Set V) : Prop where
  good : Good G A S C
  acc : Account G A S C
  sep : Separated G A C

lemma Closed.localSize (h : Closed G A S C) (f : Fence G A K L) :
    (C ∩ K).ncard ≤ 7 * (S ∩ K).ncard + 12 * L.ncard := by
  have := h.acc K L f
  have := ncard_mono (show C ∩ L ⊆ L from inter_subset_right)
  omega

lemma Closed.size (h : Closed G A S C) : C.ncard ≤ 7*S.ncard := by
  have := h.localSize (K := univ) (L := ∅) (fun _ _ _ _ _ => Or.inl trivial)
  simpa using this

lemma Closed.spread (h : Closed G A S C) {f : V → ℕ} (sl : Slow G A f)
    (zero : ∀ y ∈ S, f y = 0) (hx : x ∈ C) {b : ℕ} (sz : S.ncard ≤ 2^b) :
    2 * f x ≤ 15 + b*7 := by
  let q : Gauge G A S := {
    region := Set.univ, mark := S, ht := f, slow := sl, zero := zero
    out := fun _ _ h => False.elim (h trivial)
    seed := fun _ hy _ => hy
    enter := fun _ _ _ _ _ h => False.elim (h trivial) }
  have m : (comp G C x ∩ S).ncard ≤ 2^b :=
    (ncard_mono inter_subset_right).trans sz
  have h1 : f x ≤ 7 + rise (2^b) :=
    budgetBound (budgetMono (h.good.2.2 q x hx trivial) m)
  have hc : Nat.clog 2 ((2^b)^7) ≤ b*7 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by rw [Nat.pow_mul])
  unfold rise at h1
  omega

theorem close (G : SimpleGraph V) (sa : S ⊆ A) : ∃ C, Closed G A S C := by
  classical
  have hs : Good G A S S := by
    refine ⟨Subset.rfl, sa, ?_⟩
    intro g x hx rx
    exact budgetSmall (by rw [g.zero x hx]; decide)
      ((Set.ncard_pos).mpr ⟨x,reflL G hx,g.seed x hx rx⟩)
  have ex : ∃ n : ℕ, ∃ C, Good G A S C ∧ Account G A S C ∧ Cᶜ.ncard = n :=
    ⟨_,S,hs,initAccount _ _ _,rfl⟩
  obtain ⟨C,hc,acc,hmin⟩ := Nat.find_spec ex
  refine ⟨C,hc,acc,?_⟩
  intro v l u lu hu st va cl cu
  induction n : u-l using Nat.strong_induction_on generalizing l u with
  | h n ih =>
    by_cases h : ∃ i, l < i ∧ i < u ∧ v i ∈ C
    · obtain ⟨i,a,b,c⟩ := h
      exact transL (ih (i-l) (by omega) l i a.le (by omega) (subSteps st le_rfl b.le)
        (subIn va le_rfl b.le) cl c rfl)
        (ih (u-i) (by omega) i u b.le (by omega) (subSteps st a.le le_rfl)
          (subIn va a.le le_rfl) c cu rfl)
    by_contra ne
    have hh := mergeGood hc st va hu cl cu ne
    have ha := mergeAccount acc st va lu hu cl cu ne (fun j a b c => h ⟨j,a,b,c⟩)
    have lt : (C ∪ track v l u)ᶜ ⊂ Cᶜ := by
      refine ⟨fun _ h a => h (Or.inl a), ?_⟩
      intro sub
      apply ne
      apply walkL st _ lu
      intro i a b
      by_contra hn
      exact sub hn (Or.inr ⟨i,a,b,rfl⟩)
    have := Nat.find_min' ex ⟨_,hh,ha,rfl⟩
    have := Set.ncard_lt_ncard lt
    omega
end Lax278242Proofs.PolynomialSix
