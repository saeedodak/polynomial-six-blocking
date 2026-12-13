import Lax420267Proofs.Band

/-! Combining the bands and lifting a partition of the contracted residual graph. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Geometry Lax420267Proofs.Separators
  Lax420267Proofs.Transversal Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


variable {p q : V → Set V} {g f : V → ℕ} {r F : ℕ}

def productBound (t Δ : ℕ) := 1350*t*Δ^2*(small t Δ)^3

lemma residual (lf : Layered G f k) (hr : 2 ≤ r) (ht : t = 3*k*r)
    (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ) :
    Residual G (gap r ∘ f) (small t Δ) (productBound t Δ) := by
  intro Z pos q qp
  have th := minorThin qp (restThin hr lf pos)
  rw [← ht] at th
  have pt : 0 < t := by rw [ht]; exact Nat.mul_pos (Nat.mul_pos (by decide) hk) (by omega)
  have pm : 0 < small t Δ := by unfold small limit; positivity
  obtain ⟨e,le⟩ := detached pt (Nat.mul_pos pm hd) (contractDeg qp deg) (balanced th)
  have h := liftPairs qp (pairParts le) (pairBlock le)
  have eq : 90*t*(small t Δ*Δ)*(15*(small t Δ*Δ))*small t Δ = productBound t Δ := by
    unfold productBound; ring
  rwa [eq] at h

lemma fill (pk : Pack G (Band g r) W p g a t Δ)
    (lay : Layering G g) (room : 2*a+7 ≤ r)
    (pos : 0 < small t Δ) (big : large t Δ ≤ F)
    (res : Residual G g (small t Δ) F) : HasBlocking G 6 F := by
  classical
  let A := Band g r
  let H := {x | x ∈ A ∧ ∀ y ∈ p x, g y ≤ 2*a}
  let Z := Hᶜ
  have hs : ∀ x ∈ H, p x ⊆ H := by
    intro x h z m
    obtain ⟨_,sub,_,_,e⟩ := pk.parts x h.1
    exact ⟨sub m,by rw [e z m]; exact h.2⟩
  have zs : ∀ x ∈ Z, x ∈ A → (p x).ncard ≤ small t Δ ∧ ∀ y ∈ p x, 0 < g y :=
    fun x h c => (pk.site x c).resolve_left (fun s => h ⟨c,s⟩)
  have zp : ∀ x ∈ Z, 0 < g x := by
    intro x h
    by_cases c : x ∈ A
    · exact (zs x h c).2 x (pk.parts x c).1
    change ¬ g x ≤ r at c
    omega
  let q := fun x => if x ∈ A then p x else {x}
  have qp : Parts G Z q (small t Δ) := by
    intro x h
    by_cases c : x ∈ A
    · obtain ⟨m,sub,_,con,e⟩ := pk.parts x c
      change x ∈ (if x ∈ A then p x else {x}) ∧ _
      simp only [q, if_pos c]
      refine ⟨m,?_,(zs x h c).1,con,?_⟩
      · intro z hz hn
        apply h
        exact ⟨c,by rw [← e z hz]; exact hn.2⟩
      · intro z hz
        rw [if_pos (sub hz),e z hz]
    · simp only [q,if_neg c]
      refine ⟨rfl,singleton_subset_iff.mpr h,by rw [ncard_singleton]; omega,?_,?_⟩
      · rintro i rfl j rfl; exact reflL G rfl
      rintro y rfl; rw [if_neg c]
  obtain ⟨w,wp,bl,co⟩ := res Z zp q qp
  let d := fun x => if x ∈ H then p x else w x
  have dh : ∀ x ∈ H, d x = p x := fun x h => if_pos h
  have dz : ∀ x ∈ Z, d x = w x := fun x h => if_neg h
  have same : ∀ x ∈ A, ∀ y ∈ p x, d x = d y := by
    intro x c y m
    have e := (pk.parts x c).2.2.2.2 y m
    by_cases h : x ∈ H
    · rw [dh _ h,dh _ (hs _ h m),e]
    have nh : y ∈ Z := fun hy => h ⟨c,by rw [← e]; exact hy.2⟩
    rw [dz _ h,dz _ nh]
    exact co x h y (by simpa only [q,if_pos c] using m)
  refine ⟨d,?_,?_⟩
  · intro x _
    by_cases h : x ∈ H
    · obtain ⟨m,_,s,con,e⟩ := pk.parts x h.1
      rw [dh x h]
      exact ⟨m,subset_univ _,s.trans big,con,fun y n => (same _ h.1 _ n).symm.trans (dh x h)⟩
    obtain ⟨m,sub,s,con,e⟩ := wp x h
    rw [dz x h]
    exact ⟨m,subset_univ _,s,con,fun y n => (dz y (sub n)).trans (e _ n)⟩
  intro v l u st va cl
  by_contra! h
  have s : Short G d v l (l+7) :=
    ⟨subSteps st le_rfl (by omega),subClean cl le_rfl (by omega),le_rfl⟩
  by_cases hit : ∃ i, l ≤ i ∧ i ≤ l+7 ∧ v i ∈ H
  · obtain ⟨i,c,b,hi⟩ := hit
    have ins : Inside A v l (l+7) := by
      intro j e f
      have := nearby (A := univ) (f := g) (fun _ _ _ _ e => lay e) s.st
        (fun _ _ _ => trivial) s.len e f c b
      have := hi.2 _ (pk.parts _ hi.1).1
      change g (v j) ≤ r
      omega
    have ps : Short G p v l (l+7) := by
      refine ⟨s.st,?_,s.len⟩
      intro j z e n b eq
      apply s.cl _ _ e n b
      apply same _ (ins _ e (by omega))
      rw [eq]
      exact (pk.parts _ (ins _ (by omega) b)).1
    have := (pk.count _ _ _ ps ins).1
    omega
  have iz : Inside Z v l (l+7) := fun j c d a => hit ⟨j,c,d,a⟩
  have := bl _ _ _ s.st iz (changeShort s iz dz).cl
  omega

lemma layers (lf : Layered G f k) (hr : 2 ≤ r) (ht : t = 3*k*r)
    (hk : 0 < k) (hd : 0 < Δ) (deg : DegreeAtMost G Δ)
    {b : ℕ} (num : large t Δ ≤ 2^b) (ba : 15+b*7 ≤ 2*a)
    (room : 2*a+7 ≤ r) (big : large t Δ ≤ productBound t Δ) :
    HasBlocking G 6 (productBound t Δ) := by
  let g := gap r ∘ f
  have pt : 0 < t := by rw [ht]; exact Nat.mul_pos (Nat.mul_pos (by decide) hk) (by omega)
  have pm : 0 < small t Δ := by unfold small limit; positivity
  have lay : Layering G g := gapLayer hr lf.1
  have thin : Thin G (Band g r) t := by
    intro F fam
    obtain ⟨T,sub,sz,hit⟩ := bandThin hr lf F fam
    refine ⟨T,sub,sz.trans ?_,hit⟩
    rw [ht,show 3*k*r = k*(3*r) by ring]
    exact Nat.mul_le_mul_left k (by omega)
  have pack : ∃ p, Pack G (Band g r) ∅ p g a t Δ := by
    apply componentPack
    intro x h
    exact bandPack (balanced thin) pt hd deg lay num ba (compSub G _ x)
      ⟨x,reflL G h⟩ (by simp)
  obtain ⟨p,hp⟩ := pack
  exact fill hp lay room pm big (residual lf hr ht hk hd deg)
end Lax420267Proofs.PolynomialSix
