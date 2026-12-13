import Lax278242Proofs.Basic
import Mathlib.Tactic.Linarith

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

def Detached (G : SimpleGraph V) (A B : Set V) :=
  ∀ x ∈ A, x ∉ B → ∀ y ∈ B, ∀ z ∈ B, G.Adj x y → G.Adj x z → Link G B y z

variable [Finite V]
theorem detach (G : SimpleGraph V) (sub : S ⊆ A) :
    ∃ B, S ⊆ B ∧ B ⊆ A ∧ B.ncard ≤ 2*S.ncard ∧ Detached G A B := by
  classical
  let ok := fun B : Set V => S ⊆ B ∧ B ⊆ A ∧ ∃ T : Set V, B.ncard+T.ncard ≤ 2*S.ncard ∧
    ∀ x ∈ B, ∃ t ∈ T, Link G B x t
  have ex : ∃ n, ∃ B, ok B ∧ Bᶜ.ncard = n := by
    refine ⟨_,S,⟨Subset.rfl,sub,S,by omega,?_⟩,rfl⟩
    exact fun x h => ⟨x,h,reflL G h⟩
  obtain ⟨B,⟨sb,ba,T,ct,rep⟩,sz⟩ := Nat.find_spec ex
  refine ⟨B,sb,ba,by omega,?_⟩
  intro x xa xb y yb z zb xy xz
  by_contra hn
  obtain ⟨r,rt,yr⟩ := rep _ yb
  obtain ⟨s,st,zs⟩ := rep _ zb
  have rs : s ≠ r := fun e => hn (transL yr (symL (e ▸ zs : Link G B z r)))
  let C := insert x B
  have bc : B ⊆ C := subset_insert _ _
  have xc : x ∈ C := mem_insert _ _
  have xs : Link G C x s := transL (edgeL xc (bc zb) xz) (monoL zs bc)
  have xr : Link G C x r := transL (edgeL xc (bc yb) xy) (monoL yr bc)
  have hc : ok C := by
    refine ⟨sb.trans bc,insert_subset xa ba,T \ {r},?_,?_⟩
    · have a : C.ncard = B.ncard + 1 := ncard_insert_of_notMem xb
      have q := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr rt)
      rw [ncard_singleton] at q
      omega
    · rintro i (hi|hi)
      · subst i; exact ⟨s,⟨st,rs⟩,xs⟩
      obtain ⟨t,tt,it⟩ := rep _ hi
      by_cases e : t = r
      · subst t
        exact ⟨s,⟨st,rs⟩,transL (monoL it bc) (transL (symL xr) xs)⟩
      exact ⟨t,⟨tt,e⟩,monoL it bc⟩
  have hs : Cᶜ ⊂ Bᶜ := ⟨fun _ h k => h (bc k),fun k => k xb xc⟩
  have := Nat.find_min' ex ⟨_,hc,rfl⟩
  have := ncard_lt_ncard hs
  omega

theorem coverSize {I : Type} [Finite I] (index : Set I) (pieces : I → Set V)
    (bd : ∀ i ∈ index, (pieces i).ncard ≤ k)
    (sub : ∀ x ∈ A, ∃ i ∈ index, x ∈ pieces i) :
    A.ncard ≤ index.ncard * k := by
  classical
  induction index, Set.toFinite index using Set.Finite.induction_on generalizing A with
  | empty =>
    have : A = ∅ := eq_empty_of_forall_notMem fun x h => by
      obtain ⟨i,a,_⟩ := sub _ h
      exact a
    simp [this]
  | @insert i J h _ ih =>
    have sm : (A \ pieces i).ncard ≤ J.ncard * k := by
      apply ih (fun j hj => bd j (mem_insert_of_mem _ hj))
      intro x hx
      obtain ⟨j,hj,hxj⟩ := sub x hx.1
      rcases hj with rfl|hj
      · exact False.elim (hx.2 hxj)
      · exact ⟨j,hj,hxj⟩
    have sb : A ⊆ (A \ pieces i) ∪ pieces i :=
      fun x a => or_iff_not_imp_right.mpr fun h => ⟨a,h⟩
    have := (ncard_mono sb).trans (ncard_union_le _ _)
    have := bd i (mem_insert _ _)
    rw [ncard_insert_of_notMem h,Nat.add_mul,one_mul]
    omega

def frontier (G : SimpleGraph V) (A B : Set V) :=
  {x | x ∈ A \ B ∧ ∃ y ∈ B, G.Adj x y}

theorem frontierSize (deg : DegreeAtMost G Δ) : (frontier G A B).ncard ≤ B.ncard * Δ := by
  apply coverSize B (fun y => {x | G.Adj y x}) (fun i _ => deg i)
  rintro x ⟨_,y,hy,e⟩
  exact ⟨y,hy,e.symm⟩

end Lax278242Proofs
