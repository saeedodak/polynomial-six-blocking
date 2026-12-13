import Lax278242Proofs.Main

open Lax278242.Graphs Lax278242.Sphere Lax278242.Transversal
open Set
namespace Lax278242Proofs
variable {W E F : Type} {x y z : W} {edge : E → Set W} {U : Set E}

variable [Finite W] [Finite E] [Finite F] {face : F → Set W}
namespace Mesh

theorem countBoth {I J : Type} [Finite I] [Finite J] (A : Set I) (B : Set J)
    (Ifflag : I → J → Prop) :
    ∑ i ∈ (toFinite A).toFinset, {j | j ∈ B ∧ Ifflag i j}.ncard =
      ∑ j ∈ (toFinite B).toFinset, {i | i ∈ A ∧ Ifflag i j}.ncard := by
  classical
  have count {X : Type} [Finite X] (S : Set X) (p : X → Prop) :
      {x | x ∈ S ∧ p x}.ncard = ∑ x ∈ (toFinite S).toFinset, if p x then 1 else 0 := by
    rw [ncard_eq_toFinset_card, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x; simp
  simp_rw [count]
  rw [Finset.sum_comm]

omit [Finite W] [Finite E] [Finite F] in
theorem valence (inj : Function.Injective edge)
    (pair : ∀ e, (edge e).ncard = 2) (tr : ∀ i, (face i).ncard = 3)
    (side : ∀ i x y, x ∈ face i → y ∈ face i → x ≠ y → ∃ e, edge e = {x,y})
    {i : F} (a : x ∈ face i) : {e | x ∈ edge e ∧ edge e ⊆ face i}.ncard = 2 := by
  have h : (face i \ {x}).ncard = 2 := by rw [ncard_sdiff_singleton_of_mem a,tr]
  obtain ⟨y,z,ne,eq⟩ := ncard_eq_two.mp h
  have yb : y ∈ face i \ {x} := by rw [eq];simp
  have zb : z ∈ face i \ {x} := by rw [eq];simp
  obtain ⟨s,hs⟩ := side i x y a yb.1 (Ne.symm (show y ≠ x from yb.2))
  obtain ⟨t,ht⟩ := side i x z a zb.1 (Ne.symm (show z ≠ x from zb.2))
  have st : s ≠ t := by
    intro g
    have q : y ∈ edge s := by rw [hs];simp
    rw [g,ht] at q
    exact q.elim (fun h => yb.2 h) (fun h => ne h)
  apply ncard_eq_two.mpr
  refine ⟨s,t,st,?_⟩
  ext e
  constructor
  · rintro ⟨m,sub⟩
    have q := ncard_sdiff_singleton_of_mem m
    rw [pair] at q
    obtain ⟨u,eu⟩ := ncard_eq_one.mp q
    have bu : u ∈ edge e \ {x} := by rw [eu];rfl
    have ux : u ∈ face i \ {x} := ⟨sub bu.1,bu.2⟩
    have ee : edge e = {x,u} := by
      ext w
      have hh := Set.ext_iff.mp eu w
      simp only [mem_sdiff,mem_singleton_iff,mem_insert_iff] at hh ⊢
      by_cases hw : w = x
      · subst w; simp [m]
      tauto
    rw [eq] at ux
    simp only [mem_insert_iff,mem_singleton_iff] at ux
    rcases ux with rfl|rfl
    · exact .inl (inj (ee.trans hs.symm))
    · exact .inr (inj (ee.trans ht.symm))
  · rintro (rfl|rfl)
    · rw [mem_ofPred_eq,hs]; exact ⟨mem_insert _ _,insert_subset a (singleton_subset_iff.mpr yb.1)⟩
    · rw [mem_ofPred_eq,ht]; exact ⟨mem_insert _ _,insert_subset a (singleton_subset_iff.mpr zb.1)⟩

omit [Finite W] in
/-- Every cut of a cycle of incident triangles has even size. Double count
face-edge incidences on one side to rule out a cut of size one. -/
theorem robust (inj : Function.Injective edge) (pair : ∀ e, (edge e).ncard = 2)
    (tr : ∀ i, (face i).ncard = 3)
    (side : ∀ i x y, x ∈ face i → y ∈ face i → x ≠ y → ∃ e, edge e = {x,y})
    (two : ∀ e, (dual edge face e).ncard = 2)
    (plain : ∀ x, ConnectedIn (graph (dual edge face) {e | x ∈ edge e}) (star face x))
    (x : W) (O : Set E) (om : O.ncard ≤ 1) :
    ConnectedIn (graph (dual edge face) {e | x ∈ edge e ∧ e ∉ O}) (star face x) := by
  classical
  intro i hi j hj
  let G := graph (dual edge face) {e | x ∈ edge e ∧ e ∉ O}
  let A := comp G (star face x) i
  have start : i ∈ A := reflL _ hi
  by_contra hn
  have cut : ∃ e, x ∈ edge e ∧ ∃ a ∈ dual edge face e, a ∈ A ∧
      ∃ b ∈ dual edge face e, b ∉ A := by
    by_contra no
    apply hn
    apply (plain x _ hi _ hj).2.2 (fun t => t ∈ A) start
    rintro a _ b _ ⟨_,e,xe,ae,be⟩ u
    by_contra v
    exact no ⟨e,xe,a,ae,u,b,be,v⟩
  obtain ⟨e,xe,a,ae,ma,b,be,nb⟩ := cut
  let B := {f | x ∈ edge f ∧ ∃ i ∈ A, i ∈ dual edge face f}
  have eb : e ∈ B := ⟨xe,a,ma,ae⟩
  have eo : e ∈ O := by
    by_contra no
    have ne : a ≠ b := fun eq => nb (eq ▸ ma)
    exact nb (transL ma (edgeL ma.2.1 (show b ∈ star face x from be xe)
      (show G.Adj a b from ⟨ne,e,⟨xe,no⟩,ae,be⟩)))
  have count := countBoth A B (fun i f => edge f ⊆ face i)
  have left : ∀ i ∈ (toFinite A).toFinset, {f | f ∈ B ∧ edge f ⊆ face i}.ncard = 2 := by
    intro t mt
    have h : t ∈ A := (Finite.mem_toFinset _).mp mt
    have eq : {f | f ∈ B ∧ edge f ⊆ face t} = {f | x ∈ edge f ∧ edge f ⊆ face t} :=
      Set.ext fun _ => ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,t,h,g.2⟩,g.2⟩⟩
    rw [eq]
    exact valence inj pair tr side (show x ∈ face t from h.2.1)
  have right : ∀ f ∈ (toFinite B).toFinset,
      {t | t ∈ A ∧ edge f ⊆ face t}.ncard + (if f = e then 1 else 0) = 2 := by
    intro f mf
    obtain ⟨xf,t,mt,tf⟩ := (show f ∈ B from (Finite.mem_toFinset _).mp mf)
    split
    · rename_i h; subst f
      have eq : {t | t ∈ A ∧ edge e ⊆ face t} = dual edge face e \ {b} := by
        ext u
        constructor
        · exact fun h => ⟨h.2,fun k => nb ((show u = b from k) ▸ h.1)⟩
        · rintro ⟨h,k⟩
          have sub : ({a,b} : Set F) ⊆ dual edge face e :=
            insert_subset ae (singleton_subset_iff.mpr be)
          have ex := eq_of_subset_of_ncard_le sub
            (by rw [two,ncard_pair (show a ≠ b from fun q => nb (q ▸ ma))])
          refine ⟨?_,h⟩
          rw [← ex] at h
          rw [h.resolve_right k]; exact ma
      rw [eq,ncard_sdiff_singleton_of_mem be,two]
    · rename_i ne
      have no : f ∉ O := fun p => ne ((ncard_le_one).mp om _ p _ eo)
      have eq : {i | i ∈ A ∧ edge f ⊆ face i} = dual edge face f := by
        refine Set.ext fun u => ⟨fun p => p.2,fun h => ⟨?_,h⟩⟩
        by_cases tu : t = u
        · exact tu ▸ mt
        exact transL mt (edgeL mt.2.1 (show u ∈ star face x from h xf)
          (show G.Adj t u from ⟨tu,f,⟨xf,no⟩,tf,h⟩))
      rw [eq,two,add_zero]
  have sum := Finset.sum_congr rfl right
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos ((Finite.mem_toFinset _).mpr eb),
    ← count,Finset.sum_congr rfl left,Finset.sum_const,Finset.sum_const] at sum
  simp only [smul_eq_mul] at sum
  omega

end Mesh
end Lax278242Proofs
