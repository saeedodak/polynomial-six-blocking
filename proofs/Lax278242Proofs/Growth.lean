import Lax278242Proofs.LogBounds
import Lax278242Proofs.Numbers

/-! The sharper bound as a real asymptotic estimate along the natural numbers. -/

set_option autoImplicit false
open Set Lax278242 Lax278242.Graphs Lax278242Proofs Real Filter Asymptotics
namespace Lax278242Proofs.PolynomialSix

def planarWidth (n : ℕ) := if n = 0 then 1 else width 3 n

theorem positive (n : ℕ) : 0 < planarWidth n := by
  by_cases z : n = 0
  · simp [planarWidth,z]
  have hn := Nat.pos_of_ne_zero z
  have hc : 0 < ell 3 n := Nat.clog_pos (by decide) (by omega)
  rw [planarWidth,if_neg z]
  unfold width
  positivity

theorem belowPoly (n : ℕ) : planarWidth n ≤ 10^33*(n+1)^27 := by
  by_cases z : n = 0
  · subst n; decide
  rw [planarWidth,if_neg z]
  exact polynomialEstimate (Nat.pos_of_ne_zero z)

theorem logScale {n : ℕ} (h : 4 ≤ n) : (ell 3 n : ℝ) ≤ 3*logb 2 n := by
  have hn : 0 < n := by omega
  have h0 := (logStart h).1
  have h1 := (logCeil (6*n) (by omega)).2
  rw [Nat.cast_mul,Nat.cast_ofNat,logb_mul (by norm_num) (by positivity)] at h1
  have h2 := logLimit (x := 6) (by norm_num) 3 (by norm_num)
  change (Nat.clog 2 (6*n) : ℝ) ≤ _
  norm_num at h2
  linarith

theorem growthChecked :
    (fun n : ℕ => (planarWidth n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^26 * (logb 2 n)^4) := by
  apply IsBigO.of_bound (500*6300^3*(3072*3*3)^4*2^24)
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n h
  have hn : 0 < n := by omega
  have ha : (n : ℝ)+1 ≤ 2*(n : ℝ) := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  have he := logScale h
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (planarWidth n))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [planarWidth,if_neg hn.ne']
  unfold width
  push_cast
  calc
    _ ≤ 500*6300^3 * (3072*3*(3*logb 2 n))^4 * (n:ℝ)^2 * (2*(n:ℝ))^24 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) ha _) (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      norm_num
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left he (by positivity)) _
    _ = _ := by ring

end Lax278242Proofs.PolynomialSix
