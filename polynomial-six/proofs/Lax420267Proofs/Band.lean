import Lax420267Proofs.Arms

/-! Gluing component partitions and induction on the size of the active set. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Geometry Lax420267Proofs.Separators
  Lax420267Proofs.Transversal Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


variable {p q : V → Set V} {g : V → ℕ}

lemma smallLarge (t Δ : ℕ) : small t Δ ≤ large t Δ := by
  unfold large
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_right _ (by positivity))

lemma componentPack
    (each : ∀ x ∈ A, ∃ p, Pack G (comp G A x) W p g a t Δ) :
    ∃ p, Pack G A W p g a t Δ := by
  classical
  have choose : ∀ B : Set V, ∃ p, (∃ x ∈ A, B = comp G A x) → Pack G B W p g a t Δ := by
    intro B
    by_cases h : ∃ x ∈ A, B = comp G A x
    · obtain ⟨x,hx,rfl⟩ := h
      obtain ⟨p,hp⟩ := each x hx
      exact ⟨p,fun _ => hp⟩
    exact ⟨fun _ => ∅,fun z => False.elim (h z)⟩
  let f := fun B => (choose B).choose
  let p := fun x => f (comp G A x) x
  have ok : ∀ x ∈ A, Pack G (comp G A x) W (f (comp G A x)) g a t Δ :=
    fun z hz => (choose _).choose_spec ⟨z,hz,rfl⟩
  have same : ∀ z, ∀ i ∈ comp G A z, p i = f (comp G A z) i := by
    intro z i hi
    unfold p
    rw [eqComp hi]
  refine ⟨p,?_,fun z hz => (ok z hz).site z (reflL G hz),?_⟩
  · intro z hz
    obtain ⟨m,sub,sz,con,eq⟩ := (ok z hz).parts z (reflL G hz)
    exact ⟨m,sub.trans (compSub G A z),sz,con,fun y hy => (same z y (sub hy)).trans (eq y hy)⟩
  intro v l u s va
  by_cases lu : l ≤ u
  · have inC : Inside (comp G A (v l)) v l u :=
      fun z c d => walkL (subSteps s.st le_rfl d) (subIn va le_rfl d) c
    exact (ok (v l) (va _ le_rfl lu)).count v l u (changeShort s inC (same _)) inC
  exact ⟨by omega,fun _ => by omega,fun _ _ => by omega⟩

lemma packRound (r : Round G A W g a t Δ Y X)
    (tail : Pack G (A \ (Y ∪ X)) (nb G A (Y ∪ X) 4) q g a t Δ) :
    ∃ p, Pack G A W p g a t Δ := by
  classical
  let p := fun x => if x ∈ Y then comp G Y x else if x ∈ X then comp G X x else q x
  have py : ∀ x ∈ Y, p x = comp G Y x := fun x h => if_pos h
  have px : ∀ x ∈ X, p x = comp G X x := fun x h =>
    (if_neg (r.xa h).2).trans (if_pos h)
  have pq : ∀ x ∈ A \ (Y ∪ X), p x = q x := fun x h =>
    (if_neg (show x ∉ Y from fun y => h.2 (.inl y))).trans
      (if_neg (fun v => h.2 (.inr v)))
  have sy : ∀ x y, Link G Y x y → p x = p y :=
    fun x y h => (py x h.1).trans ((eqComp h).trans (py y h.2.1).symm)
  have sx : ∀ x y, Link G X x y → p x = p y :=
    fun x y h => (px x h.1).trans ((eqComp h).trans (px y h.2.1).symm)
  refine ⟨p,?_,?_,?_⟩
  · intro z hz
    by_cases hit : z ∈ Y ∪ X
    · rcases hit with hy|hx
      · rw [py z hy]
        exact ⟨reflL G hy,(compSub G Y z).trans r.ya,
          (ncard_mono (compSub G Y z)).trans (r.ys.trans (smallLarge _ _)),
          connComp _ _ _,fun i hi => (sy z i hi).symm.trans (py z hy)⟩
      rw [px z hx]
      exact ⟨reflL G hx,fun i hi => (r.xa hi.2.1).1,
        (ncard_mono (compSub G X z)).trans r.xs,connComp _ _ _,
        fun i hi => (sx z i hi).symm.trans (px z hx)⟩
    obtain ⟨m,sub,sz,con,eq⟩ := tail.parts z ⟨hz,hit⟩
    rw [pq z ⟨hz,hit⟩]
    exact ⟨m,sub.trans sdiff_subset,sz,con,fun i hi => (pq i (sub hi)).trans (eq i hi)⟩
  · intro z hz
    by_cases hit : z ∈ Y ∪ X
    · rcases hit with hy|hx
      · rw [py z hy]
        exact .inr ⟨(ncard_mono (compSub G Y z)).trans r.ys,fun i hi => r.far i hi.2.1⟩
      rw [px z hx]
      exact .inl fun i hi => r.near i hi.2.1
    rw [pq z ⟨hz,hit⟩]
    exact tail.site z ⟨hz,hit⟩
  intro v l u s va
  exact countRound r sy sx (fun i j e f vi =>
    tail.count v i j (changeShort (s.sub e f) vi pq) vi) s va

theorem bandPack (bal : Balanced G U t) (ht : 0 < t) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (lay : Layering G g) {b : ℕ}
    (num : large t Δ ≤ 2^b) (ba : 15+b*7 ≤ 2*a)
    (au : A ⊆ U) (ne : A.Nonempty) (sz : (W ∩ A).ncard ≤ limit t Δ) :
    ∃ p, Pack G A W p g a t Δ := by
  classical
  induction n : A.ncard using Nat.strong_induction_on generalizing A W with
  | h n ih =>
    obtain ⟨z,hz⟩ := ne
    have ms : ∃ M, M ⊆ A ∧ W ∩ A ⊆ M ∧ M.Nonempty ∧ M.ncard ≤ limit t Δ := by
      by_cases hw : (W ∩ A).Nonempty
      · exact ⟨_,inter_subset_right,Subset.rfl,hw,sz⟩
      have empty := Set.not_nonempty_iff_eq_empty.mp hw
      have hp : 0 < limit t Δ := by unfold limit; positivity
      exact ⟨{z},singleton_subset_iff.mpr hz,by rw [empty]; exact empty_subset _,
        ⟨z,rfl⟩,by rw [ncard_singleton]; omega⟩
    obtain ⟨M,ma,wm,⟨j,hj⟩,sc⟩ := ms
    obtain ⟨Y,X,r⟩ := makeRound bal ht au ma sc hd deg lay num ba
    have tail : ∃ q, Pack G (A \ (Y ∪ X)) (nb G A (Y ∪ X) 4) q g a t Δ := by
      apply componentPack
      intro i hi
      have sub := (compSub G (A \ (Y ∪ X)) i).trans sdiff_subset
      have lt : (comp G (A \ (Y ∪ X)) i).ncard < A.ncard :=
        ncard_lt_ncard ⟨sub,fun h => (h (ma hj)).2.1.2 (r.cover hj)⟩
      exact ih _ (lt.trans_eq n) (sub.trans au) ⟨i,reflL G hi⟩ (r.child i hi) rfl
    obtain ⟨q,hq⟩ := tail
    obtain ⟨p,hp⟩ := packRound r hq
    refine ⟨p,hp.parts,hp.site,?_⟩
    intro v l u s va
    have wi : Inside W v l u → Inside M v l u :=
      fun vi i c d => wm ⟨vi i c d,va i c d⟩
    have h := hp.count v l u s va
    exact ⟨h.1,fun v => h.2.1 (wi v),fun v => h.2.2 (wi v)⟩
end Lax420267Proofs.PolynomialSix
