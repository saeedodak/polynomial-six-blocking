import Lax278242Proofs.Unite

open Lax278242.Graphs
namespace Lax278242Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax278242.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

theorem halfSize (hk : 0 < k) (sa : S ⊆ A) (eq : L ∪ R = A) (sz : 15*k ≤ S.ncard)
    (cut : (L ∩ R).ncard ≤ k) (bl : 3*(S \ L).ncard ≤ 2*S.ncard)
    (br : 3*(S \ R).ncard ≤ 2*S.ncard) :
    marks S L R ⊆ L ∧ L ⊆ A ∧ L.ncard < A.ncard ∧
    5*k ≤ (marks S L R).ncard ∧ (marks S L R).ncard ≤ S.ncard := by
  obtain ⟨c,_,b⟩ := marksSize sa eq
  have la : L ⊆ A := eq ▸ subset_union_left
  refine ⟨?_,la,ncard_lt_ncard ⟨la,?_⟩,by omega,by omega⟩
  · rintro x (a|a)
    · exact (show x ∈ L ∪ R by rw [eq]; exact sa a.1).resolve_right a.2
    exact a.1
  · intro al
    have sb : S ⊆ marks S L R := by
      intro x a
      by_cases h : x ∈ R
      · exact .inr ⟨al (sa a),h⟩
      exact .inl ⟨a,h⟩
    have := ncard_mono sb
    omega

theorem singleLevels (G : SimpleGraph V) (sz : A.ncard ≤ w) (hd : 0 < D) :
    Levels G A (fun _ => 0) w D := by
  refine ⟨fun _ _ _ _ _ => Nat.zero_le _,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ h
    simp at h
  · intro C ca _ b _ t
    apply le_trans _ (Nat.le_mul_of_pos_right w (Nat.pow_pos hd))
    exact (ncard_mono (show first C (fun _ => 0) (b+t) ⊆ A from
      fun _ h => ca h.1)).trans sz

theorem withRoot (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    (sep : Balanced G U k) (au : A ⊆ U) (sa : S ⊆ A)
    (lo : 5*k ≤ S.ncard) (mx : S.ncard ≤ 30*k*Δ) :
    ∃ d, Root G A S d k Δ := by
  induction h : A.ncard using Nat.strong_induction_on generalizing A S with
  | h n ih =>
    by_cases sz : 15*k ≤ S.ncard
    · obtain ⟨L,R,side,cut,bl,br⟩ := sep A au S sa sz
      obtain ⟨ml,la,lt,lo',hi'⟩ := halfSize hk sa side.1 sz cut bl br
      obtain ⟨mr,ra,rt,ro',rh'⟩ := halfSize hk sa ((union_comm R L).trans side.1) sz
        (by rwa [inter_comm]) br bl
      obtain ⟨d,l⟩ := ih _ (lt.trans_eq h) (la.trans au) ml lo' (hi'.trans mx) rfl
      obtain ⟨e,r⟩ := ih _ (rt.trans_eq h) (ra.trans au) mr ro' (rh'.trans mx) rfl
      exact rootsJoin hk sa side mx cut lo' ro' l r
    obtain ⟨B,sb,ba,sm,db⟩ := detach G sa
    have more := enough hk hd
    have hi : B.ncard ≤ 30*k := by omega
    have fsz : (frontier G A B).ncard ≤ 30*k*Δ :=
      (frontierSize deg).trans (Nat.mul_le_mul_right _ hi)
    have fa : frontier G A B ⊆ A \ B := fun _ h => h.1
    have lt : (A \ B).ncard < n := by
      have := ncard_sdiff_add_ncard_of_subset ba
      have := ncard_mono sb
      omega
    by_cases big : 5*k ≤ (A \ B).ncard
    · let m := max (5*k) (frontier G A B).ncard
      have hma : m ≤ (A \ B).ncard := max_le big (ncard_mono fa)
      have hmm : m ≤ 30*k*Δ := max_le (by nlinarith) fsz
      obtain ⟨T,ft,ta,te⟩ := exists_subsuperset_card_eq fa (le_max_right _ _) hma
      have lower : 5*k ≤ T.ncard := te ▸ le_max_left _ _
      have upper := te.le.trans hmm
      obtain ⟨d,rt⟩ := ih _ lt (sdiff_subset.trans au) ta lower upper rfl
      exact prefixRoot hk hd lo sb ba db sm hi rt.levels (fun _ h => rt.start _ (ft h))
        (whole rt hk upper)
    have small : (A \ B).ncard ≤ 90*k*Δ := by nlinarith
    apply prefixRoot hk hd lo sb ba db sm hi
      (singleLevels G small (show 0 < 15*Δ by omega)) (fun _ _ => rfl)
    intro t
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    exact (ncard_mono (show first (A \ B) (fun _ => 0) t ⊆ A \ B from
      fun _ h => h.1)).trans small

/--
---
conclusion: Lax278242.Separators.detached
---
Recursively split a large set of marked vertices across a balanced separation.
For a small set, detach the root and recurse on its external neighbourhood.
The count of vertices in the first levels keeps track of branching without
introducing a separate indexing tree.
-/
theorem detached {V : Type} [Finite V] {G : SimpleGraph V} {U : Set V}
    {k Δ : ℕ} (hk : 0 < k) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (sep : Balanced G U k) :
    ∃ d : V → ℕ, Levels G U d (90*k*Δ) (15*Δ) := by
  have := enough hk hd
  by_cases big : 5*k ≤ U.ncard
  · obtain ⟨S,sa,eq⟩ := exists_subset_card_eq big
    obtain ⟨d,r⟩ := withRoot hk hd deg sep Subset.rfl sa eq.ge (by nlinarith)
    exact ⟨d,r.levels⟩
  exact ⟨_,singleLevels G (by nlinarith) (by omega)⟩

end Lax278242Proofs
