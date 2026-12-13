import Lax278242Proofs.Forest

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax278242.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

theorem agreeLevels (lv : Levels G A d w D) (eq : ∀ x ∈ A, e x = d x) :
    Levels G A e w D := by
  refine ⟨?_,?_,?_⟩
  · intro x y a b adj
    rw [eq x a,eq y b]
    exact lv.1 a b adj
  · intro x a y b z c f g m n
    rw [eq x a,eq y b] at m
    rw [eq x a,eq z c] at n
    refine monoL (lv.2.1 _ a _ b _ c f g m n) ?_
    rintro u ⟨h,k⟩
    exact ⟨h,by rw [eq u h,k,eq _ b]⟩
  · intro C ca con b lo t
    have q := lv.2.2 C ca con b (fun x h => by rw [← eq x (ca h)]; exact lo _ h) t
    refine le_trans (Set.ncard_le_ncard ?_ ?_) q
    · rintro x ⟨a,h⟩
      exact ⟨a,by rw [← eq x (ca a)]; exact h⟩
    · exact Set.toFinite _

theorem unionLevels (side : Sides G A L R) (both : ∀ x ∈ L ∩ R, d x = 0)
    (ll : Levels G L d w D) (rr : Levels G R d w D)
    (tot : ∀ t, (first A d t).ncard ≤ w*D^t) : Levels G A d w D := by
  have la : L ⊆ A := side.1 ▸ subset_union_left
  have ra : R ⊆ A := side.1 ▸ subset_union_right
  refine ⟨?_,?_,?_⟩
  · intro x y a b e
    rcases side.2 x a y b e with h|h
    · exact ll.1 h.1 h.2 e
    · exact rr.1 h.1 h.2 e
  · intro x a y b z c f g m n
    rcases side.2 x a y b f with h|h <;> rcases side.2 x a z c g with j|j
    · exact monoL (ll.2.1 _ h.1 _ h.2 _ j.2 f g m n) (fun _ q => ⟨la q.1,q.2⟩)
    · have := both x ⟨h.1,j.1⟩; omega
    · have := both x ⟨j.1,h.1⟩; omega
    · exact monoL (rr.2.1 _ h.1 _ h.2 _ j.2 f g m n) (fun _ q => ⟨ra q.1,q.2⟩)
  · intro C ca con b lo t
    by_cases zero : b = 0
    · rw [zero,zero_add]
      exact le_trans (ncard_mono (fun _ h => ⟨ca h.1,h.2⟩ : first C d t ⊆ first A d t)) (tot t)
    have sub : C ⊆ L ∨ C ⊆ R := by
      by_cases cl : C ⊆ L
      · exact .inl cl
      obtain ⟨x,hx,nl⟩ := Set.not_subset.mp cl
      have xr := (show x ∈ L ∪ R by rw [side.1]; exact ca hx).resolve_left nl
      right
      intro y hy
      apply (con x hx y hy).2.2 (fun i => i ∈ R) xr
      intro i a j c e ir
      rcases side.2 i (ca a) j (ca c) e with p|p
      · have := both i ⟨p.1,ir⟩; have := lo i a; omega
      exact p.2
    exact sub.elim (fun h => ll.2.2 _ h con b lo t) (fun h => rr.2.2 _ h con b lo t)

def marks (S L R : Set V) := (S \ R) ∪ (L ∩ R)

theorem marksSize (sa : S ⊆ A) (eq : L ∪ R = A) :
    (marks S L R).ncard = (S \ R).ncard + (L ∩ R).ncard ∧
    (marks S L R).ncard + (marks S R L).ncard ≤ S.ncard + 2*(L ∩ R).ncard ∧
    S.ncard ≤ (marks S L R).ncard + (S \ L).ncard := by
  have dis : Disjoint (S \ R) (S \ L) := by
    refine disjoint_left.mpr ?_
    intro x h j
    have a := sa h.1
    rw [← eq] at a
    exact a.elim j.2 h.2
  have s : (S \ R) ∪ (S \ L) ⊆ S := fun _ h => h.elim And.left And.left
  have t : S ⊆ marks S L R ∪ (S \ L) := by
    intro x a
    by_cases xl : x ∈ L
    · by_cases xr : x ∈ R
      · exact .inl (.inr ⟨xl,xr⟩)
      exact .inl (.inl ⟨a,xr⟩)
    exact .inr ⟨a,xl⟩
  have ll : (marks S L R).ncard = (S \ R).ncard + (L ∩ R).ncard :=
    ncard_union_eq (disjoint_left.mpr (fun _ a b => a.2 b.2))
  have rr : (marks S R L).ncard = (S \ L).ncard + (R ∩ L).ncard :=
    ncard_union_eq (disjoint_left.mpr (fun _ a b => a.2 b.2))
  rw [inter_comm R L] at rr
  have n := ncard_mono s
  rw [ncard_union_eq dis] at n
  exact ⟨ll,by omega,(ncard_mono t).trans (ncard_union_le _ _)⟩

/-- Identify the two roots. The separator is included in both root bags.
Counting it once preserves the slack needed for the next induction step. -/
theorem rootsJoin (hk : 0 < k) (sa : S ⊆ A) (side : Sides G A L R)
    (mx : S.ncard ≤ 30*k*Δ) (cut : (L ∩ R).ncard ≤ k)
    (lo : 5*k ≤ (marks S L R).ncard) (ro : 5*k ≤ (marks S R L).ncard)
    (l : Root G L (marks S L R) d k Δ) (r : Root G R (marks S R L) e k Δ) :
    ∃ f, Root G A S f k Δ := by
  classical
  let f := fun x => if x ∈ L then d x else e x
  have fl : ∀ x ∈ L, f x = d x := fun _ h => if_pos h
  have both : ∀ x ∈ L ∩ R, f x = 0 :=
    fun x a => (fl x a.1).trans (l.start _ (.inr a))
  have fr : ∀ x ∈ R, f x = e x := by
    intro x a
    by_cases xl : x ∈ L
    · rw [both x ⟨xl,a⟩,r.start x (.inr ⟨a,xl⟩)]
    exact if_neg xl
  have eq : ∀ t, first A f t = first L d t ∪ first R e t := by
    intro t
    ext x
    simp only [first,← side.1, mem_ofPred_eq,mem_union]
    constructor
    · rintro ⟨a|a,h⟩
      · exact .inl ⟨a,by rwa [← fl x a]⟩
      · exact .inr ⟨a,by rwa [← fr x a]⟩
    · rintro (⟨a,h⟩|⟨a,h⟩)
      · exact ⟨.inl a,by rwa [fl x a]⟩
      · exact ⟨.inr a,by rwa [fr x a]⟩
  have s := (marksSize sa side.1).2.1
  have small : (first A f 0).ncard + 5*k ≤ 3*S.ncard := by
    have it : L ∩ R ⊆ first L d 0 ∩ first R e 0 :=
      fun x a => ⟨⟨a.1,(l.start _ (.inr a)).le⟩,⟨a.2,(r.start _ (.inr ⟨a.2,a.1⟩)).le⟩⟩
    have := ncard_mono it
    have := ncard_union_add_ncard_inter (first L d 0) (first R e 0)
    rw [eq]
    have := l.small; have := r.small
    omega
  have cost : ∀ t, 2*k * (first A f (t+1)).ncard ≤
      (S.ncard - 2*k) * (90*k*Δ * (15*Δ)^t) := by
    intro t
    rw [eq]
    apply le_trans (Nat.mul_le_mul_left _ (ncard_union_le _ _))
    rw [Nat.mul_add]
    apply le_trans (Nat.add_le_add (l.budget t) (r.budget t))
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨f,⟨unionLevels side both (agreeLevels l.levels fl) (agreeLevels r.levels fr) ?_,?_,small,cost⟩⟩
  · intro t
    cases t with
    | zero => rw [pow_zero,mul_one]; nlinarith
    | succ t =>
      rw [pow_succ]
      exact (topBudget hk mx (cost t)).trans (le_of_eq (by ring))
  · intro x a
    by_cases xl : x ∈ L
    · by_cases xr : x ∈ R
      · exact both _ ⟨xl,xr⟩
      exact (fl _ xl).trans (l.start _ (.inl ⟨a,xr⟩))
    exact (show f x = e x from if_neg xl).trans (r.start _ (.inl ⟨a,xl⟩))

end Lax278242Proofs
