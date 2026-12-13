import Lax278242Proofs.Contract
import Lax278242.Transversal

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax278242.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

open Lax278242.Transversal

def WholeParts (G : SimpleGraph V) (A X : Set V) :=
  X ⊆ A ∧ ∀ x ∈ X, ∀ y ∈ A, G.Adj x y → y ∈ X

omit [Finite V] in
theorem lump (G : SimpleGraph V) (A : Set V) (x : V) :
    WholeParts G A (comp G A x) :=
  ⟨compSub _ _ _,fun _ a _ b e => transL a (edgeL a.2.1 b e)⟩

theorem chooseSide (G : SimpleGraph V) (A S : Set V)
    (light : ∀ x ∈ A, 2 * (S ∩ comp G A x).ncard ≤ S.ncard) :
    ∃ X, WholeParts G A X ∧ 3*(S ∩ X).ncard ≤ 2*S.ncard ∧
      (S.ncard ≤ 3*(S ∩ X).ncard ∨ A ⊆ X) := by
  classical
  by_cases large : ∃ x ∈ A, S.ncard ≤ 3*(S ∩ comp G A x).ncard
  · obtain ⟨x,a,b⟩ := large
    have := light x a
    exact ⟨_,lump G A x,by omega,.inl b⟩
  let ok := fun X => WholeParts G A X ∧ 3*(S ∩ X).ncard ≤ 2*S.ncard
  have ex : ∃ n, ∃ X, ok X ∧ Xᶜ.ncard = n := by
    refine ⟨_,∅,⟨⟨empty_subset _,fun _ h => False.elim h⟩,?_⟩,rfl⟩
    simp
  obtain ⟨X,⟨hx,small⟩,eq⟩ := Nat.find_spec ex
  refine ⟨X,hx,small,or_iff_not_imp_left.mpr ?_⟩
  intro hn x a
  by_contra nx
  let Y := comp G A x
  have b := lump G A x
  have h : ¬ S.ncard ≤ 3*(S ∩ Y).ncard := fun h => large ⟨x,a,h⟩
  have good : ok (X ∪ Y) := by
    refine ⟨⟨union_subset hx.1 b.1,?_⟩,?_⟩
    · rintro i (m|m) j c e
      · exact .inl (hx.2 _ m _ c e)
      · exact .inr (b.2 _ m _ c e)
    · rw [inter_union_distrib_left]
      have := ncard_union_le (S ∩ X) (S ∩ Y)
      omega
  have lt : (X ∪ Y)ᶜ ⊂ Xᶜ :=
    ⟨fun _ h k => h (Or.inl k),fun k => k nx (Or.inr (reflL G a))⟩
  have := Nat.find_min' ex ⟨_,good,rfl⟩
  have := ncard_lt_ncard lt
  omega

/--
---
conclusion: Lax278242.Transversal.balanced
---
Hit all connected sets with more than half of the marks. Group the remaining
components into two sides.
-/
theorem balanced {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V} {k : ℕ}
    (thin : Thin G U k) : Balanced G U k := by
  intro A au S sa _
  let F := {C | C ⊆ A ∧ ConnectedIn G C ∧ S.ncard < 2*(S ∩ C).ncard}
  have family : Family G U F := by
    refine ⟨fun _ h => ⟨h.1.trans au,h.2.1⟩,?_⟩
    rintro X ⟨_,_,a⟩ Y ⟨_,_,b⟩
    by_contra hn
    have dis : Disjoint (S ∩ X) (S ∩ Y) :=
      disjoint_left.mpr fun x h j => hn ⟨x,h.2,j.2⟩
    have h := ncard_mono (union_subset (inter_subset_left (s := S) (t := X))
      (inter_subset_left (s := S) (t := Y)))
    rw [ncard_union_eq dis] at h
    omega
  obtain ⟨T,_,tk,hit⟩ := thin F family
  have light : ∀ x ∈ A \ T, 2*(S ∩ comp G (A \ T) x).ncard ≤ S.ncard := by
    intro x _
    by_contra hn
    have h : comp G (A \ T) x ∈ F :=
      ⟨(compSub _ _ _).trans sdiff_subset,connComp _ _ _,by omega⟩
    obtain ⟨y,a,b⟩ := hit _ h
    exact a.2.1.2 b
  obtain ⟨X,hx,big,low⟩ := chooseSide G (A \ T) S light
  let L := A \ X
  let R := X ∪ (A ∩ T)
  refine ⟨L,R,⟨?_,?_⟩,?_,?_,?_⟩
  · exact Subset.antisymm (union_subset sdiff_subset (union_subset
      (hx.1.trans sdiff_subset) inter_subset_left))
      (fun x a => by by_cases h : x ∈ X; exact .inr (.inl h); exact .inl ⟨a,h⟩)
  · have near : ∀ x ∈ X, ∀ y ∈ A, G.Adj x y → y ∈ R := by
      intro x a y b e
      by_cases c : y ∈ T
      · exact .inr ⟨b,c⟩
      exact .inl (hx.2 x a y ⟨b,c⟩ e)
    intro x a y b e
    by_cases c : x ∈ X
    · exact .inr ⟨.inl c,near _ c _ b e⟩
    by_cases f : y ∈ X
    · exact .inr ⟨near _ f _ a e.symm,.inl f⟩
    exact .inl ⟨⟨a,c⟩,⟨b,f⟩⟩
  · exact (ncard_mono (show L ∩ R ⊆ T from
      fun _ h => (h.2.resolve_left h.1.2).2)).trans tk
  · have sub : S \ L ⊆ S ∩ X :=
      fun x h => ⟨h.1,by by_contra n; exact h.2 ⟨sa h.1,n⟩⟩
    have := ncard_mono sub
    omega
  · rcases low with low|low
    · have h := ncard_mono (show S \ R ⊆ S \ (S ∩ X) from
        fun x a => ⟨a.1,fun c => a.2 (.inl c.2)⟩)
      have := ncard_sdiff_add_ncard_of_subset (show S ∩ X ⊆ S from inter_subset_left)
      omega
    · have e : S \ R = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro x ⟨a,b⟩
        exact b (.inl (low ⟨sa a,fun c => b (.inr ⟨sa a,c⟩)⟩))
      simp [e]

end Lax278242Proofs
