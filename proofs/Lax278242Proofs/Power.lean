import Lax278242.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax278242Proofs

/-- A seventh power of the component mass controls the square of the
exponential height. All comparisons are performed in the natural numbers. -/
def Budget (d m : ℕ) : Prop := 2 ^ (2*d) ≤ (4*m)^7

theorem budgetMono {d m n : ℕ} (h : Budget d m) (hm : m ≤ n) : Budget d n :=
  Nat.le_trans h (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hm) 7)

theorem budgetSmall {d m : ℕ} (hd : d ≤ 7) (hm : 0 < m) : Budget d m := by
  apply budgetMono (m := 1) _ hm
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2*d ≤ 14 by omega)) (by decide)

theorem budgetJoin {d p q a b m : ℕ} (hd : 2*d ≤ p+q+7)
    (ha : Budget p a) (hb : Budget q b) (hm : a+b ≤ m) : Budget d m := by
  apply budgetMono (m := a+b) _ hm
  unfold Budget at *
  apply Nat.mul_self_le_mul_self_iff.mp
  have ag : 4*a*b ≤ (a+b)*(a+b) := by
    rcases Nat.le_total a b with h|h
    · nlinarith [Nat.mul_le_mul h h]
    · nlinarith [Nat.mul_le_mul h h]
  calc
    _ = 2^(2*d + 2*d) := (Nat.pow_add ..).symm
    _ ≤ 2^(2*(p+q+7)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(2*p)*2^(2*q)*4^7 := by
      rw [show 2*(p+q+7) = 2*p+2*q+14 by omega, Nat.pow_add, Nat.pow_add, show (2:ℕ)^14 = 4^7 by decide]
    _ ≤ (4*a)^7*(4*b)^7*4^7 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hb)
    _ = (4*a*(4*b)*4)^7 := by rw [← Nat.mul_pow, ← Nat.mul_pow]
    _ ≤ (4*(a+b)*(4*(a+b)))^7 := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := Nat.mul_pow .. 

open Lax278242.Geometry

theorem budgetBound {d m : ℕ} (h : Budget d m) : d ≤ 7 + rise m := by
  unfold Budget at h
  rw [Nat.mul_pow] at h
  have q : 2 ^ (2*d) ≤ 2 ^ (14 + Nat.clog 2 (m^7)) := by
    rw [Nat.pow_add]
    exact h.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp q
  unfold rise
  omega

end Lax278242Proofs
