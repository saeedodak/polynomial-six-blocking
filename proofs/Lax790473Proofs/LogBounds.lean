import Lax790473.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Real
namespace Lax790473Proofs

theorem twoHigh : (1:ℝ) < 2 := by norm_num

theorem logCeil (m : ℕ) (hm : 0 < m) :
    logb 2 m ≤ (Nat.clog 2 m : ℝ) ∧ (Nat.clog 2 m : ℝ) ≤ logb 2 m + 1 := by
  have n : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have c := Real.natCeil_logb_natCast 2 m
  norm_num at c
  rw [← c]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (logb_nonneg twoHigh n)).le⟩

theorem logLimit {x : ℝ} (p : 0 < x) (t : ℕ) (h : x ≤ 2^t) :
    logb 2 x ≤ t := by
  have := logb_le_logb_of_le twoHigh p h
  rwa [logb_pow,logb_self_eq_one twoHigh,mul_one] at this

theorem logStart {Δ : ℕ} (a : 4 ≤ Δ) : 2 ≤ logb 2 Δ ∧ 1 ≤ logb 2 (logb 2 Δ) := by
  have d : (2:ℝ)^2 ≤ Δ := by norm_num; exact_mod_cast a
  have x := logb_le_logb_of_le twoHigh (by norm_num) d
  rw [logb_pow,logb_self_eq_one twoHigh,mul_one] at x
  norm_num at x
  exact ⟨x,(logb_self_eq_one twoHigh).symm.le.trans (logb_le_logb_of_le twoHigh (by norm_num) x)⟩

end Lax790473Proofs
