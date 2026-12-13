import Lax790473Proofs.Detach
import Lax790473.Separators
import Mathlib.Tactic.Ring

open Lax790473.Graphs
namespace Lax790473Proofs
variable {V : Type} {G : SimpleGraph V} {A B : Set V} {x y z : V}
  {v : ℕ → V} {l u : ℕ}

open Set
variable {S C T : Set V} {k Δ b w D : ℕ} {d : V → ℕ}

open Lax790473.Separators
variable [Finite V] {U L R : Set V} {e : V → ℕ}

def first (A : Set V) (d : V → ℕ) (n : ℕ) := {x | x ∈ A ∧ d x ≤ n}

structure Root (G : SimpleGraph V) (A S : Set V) (d : V → ℕ) (k Δ : ℕ) : Prop where
  levels : Levels G A d (90*k*Δ) (15*Δ)
  start : ∀ x ∈ S, d x = 0
  small : (first A d 0).ncard + 5*k ≤ 3*S.ncard
  budget : ∀ t : ℕ, 2*k * (first A d (t+1)).ncard ≤
    (S.ncard - 2*k) * (90*k*Δ * (15*Δ)^t)

theorem topBudget {s m : ℕ} (hk : 0 < k) (mx : s ≤ 30*k*Δ)
    (bd : 2*k*m ≤ (s-2*k) * w) : m ≤ 15*Δ*w := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
  calc
    _ ≤ (s-2*k)*w := bd
    _ ≤ (30*k*Δ)*w := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

omit [Finite V] in
theorem whole (rt : Root G A S d k Δ) (hk : 0 < k) (mx : S.ncard ≤ 30*k*Δ)
    (t : ℕ) : (first A d t).ncard ≤ 90*k*Δ * (15*Δ)^t := by
  cases t with
  | zero =>
    rw [pow_zero,mul_one]
    have := rt.small
    nlinarith
  | succ t =>
    rw [pow_succ]
    exact (topBudget hk mx (rt.budget t)).trans (le_of_eq (by ring))

theorem enough (_hk : 0 < k) (hd : 0 < Δ) : k ≤ k*Δ :=
  Nat.le_mul_of_pos_right _ hd

theorem prefixRoot (hk : 0 < k) (hd : 0 < Δ) (lo : 5*k ≤ S.ncard)
    (sa : S ⊆ B) (ba : B ⊆ A) (db : Detached G A B)
    (sm : B.ncard ≤ 2*S.ncard) (sz : B.ncard ≤ 30*k)
    (lv : Levels G (A \ B) d (90*k*Δ) (15*Δ))
    (start : ∀ x ∈ frontier G A B, d x = 0)
    (tot : ∀ t, (first (A \ B) d t).ncard ≤ 90*k*Δ * (15*Δ)^t) :
    ∃ e, Root G A S e k Δ := by
  classical
  let e := fun x => if x ∈ B then 0 else d x + 1
  have yes : ∀ x ∈ B, e x = 0 := fun _ h => if_pos h
  have no : ∀ x ∉ B, e x = d x + 1 := fun _ h => if_neg h
  have cut : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → e x ≤ e y + 1 := by
    intro x xa y ya adj
    by_cases xb : x ∈ B
    · rw [yes x xb]; omega
    rw [no x xb]
    by_cases yb : y ∈ B
    · rw [start x ⟨⟨xa,xb⟩,y,yb,adj⟩]; omega
    rw [no y yb]
    have := lv.1 ⟨xa,xb⟩ ⟨ya,yb⟩ adj
    omega
  have small : (first A e 0).ncard ≤ B.ncard := by
    apply ncard_mono
    rintro x ⟨_,h⟩
    by_contra hn
    rw [no x hn] at h
    omega
  have sum : ∀ t, (first A e (t+1)).ncard ≤ 30*k + 90*k*Δ * (15*Δ)^t := by
    intro t
    have sb : first A e (t+1) ⊆ B ∪ first (A \ B) d t := by
      rintro x ⟨a,h⟩
      by_cases xb : x ∈ B
      · exact .inl xb
      rw [no _ xb] at h
      exact .inr ⟨⟨a,xb⟩,by omega⟩
    exact ((ncard_mono sb).trans (ncard_union_le _ _)).trans (Nat.add_le_add sz (tot t))
  have more := enough hk hd
  have lower : ∀ t, 3*(30*k) ≤ 90*k*Δ * (15*Δ)^t := by
    intro t
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < 15*Δ by omega) (n := t)))
    nlinarith
  refine ⟨e,⟨⟨fun {_ _} a b => cut _ a _ b,?_,?_⟩,fun _ h => yes _ (sa h),by omega,?_⟩⟩
  · intro x xa y ya z za xy xz ey ez
    have xb : x ∉ B := fun h => by have := yes x h; omega
    by_cases hy : e y = 0
    · have yb : y ∈ B := by by_contra hn; have := no y hn; omega
      have zb : z ∈ B := by by_contra hn; have := no z hn; omega
      exact monoL (db x xa xb y yb z zb xy xz) (fun u h => ⟨ba h,(yes u h).trans hy.symm⟩)
    have yb : y ∉ B := fun h => hy (yes _ h)
    have zb : z ∉ B := fun h => by have := yes z h; omega
    rw [no _ xb,no _ yb] at ey
    rw [no _ xb,no _ zb] at ez
    refine monoL (lv.2.1 x ⟨xa,xb⟩ y ⟨ya,yb⟩ z ⟨za,zb⟩ xy xz (by omega) (by omega)) ?_
    rintro u ⟨⟨a,b⟩,eq⟩
    exact ⟨a,by rw [no u b,no y yb,eq]⟩
  · intro C ca con b bot t
    cases b with
    | zero =>
      rw [zero_add]
      apply le_trans (ncard_mono (show first C e t ⊆ first A e t from fun _ h => ⟨ca h.1,h.2⟩))
      cases t with
      | zero => rw [pow_zero,mul_one]; nlinarith
      | succ t =>
        rw [pow_succ,← mul_assoc]
        have := sum t
        have := lower t
        nlinarith
    | succ b =>
      have cb : C ⊆ A \ B := fun x h =>
        ⟨ca h,fun a => by have := yes x a; have := bot x h; omega⟩
      have cc := lv.2.2 C cb con b (fun x h => by
        have := bot x h; rw [no _ (cb h).2] at this; omega) t
      apply le_trans _ cc
      apply ncard_mono
      rintro x ⟨a,h⟩
      rw [no x (cb a).2] at h
      exact ⟨a,by omega⟩
  · intro t
    have bound := Nat.mul_le_mul_left (2*k) (sum t)
    have ll := Nat.mul_le_mul_left k (lower t)
    apply le_trans _ (Nat.mul_le_mul_right _ (show 3*k ≤ S.ncard-2*k by omega))
    nlinarith only [bound,ll,Nat.zero_le (k*k)]

end Lax790473Proofs
