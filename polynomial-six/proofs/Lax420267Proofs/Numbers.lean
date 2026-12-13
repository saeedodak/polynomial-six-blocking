import Lax420267Proofs.Finish

/-! Integer estimates for the logarithmic expression and the explicit polynomial. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Set Lax420267 Lax420267.Graphs Lax420267Proofs.Geometry Lax420267Proofs.Separators
  Lax420267Proofs.Transversal Lax420267Proofs.Structural
namespace Lax420267Proofs.PolynomialSix
variable {V : Type} [Finite V] {G : SimpleGraph V} {A U S C K L W P X Y : Set V}
  {x y : V} {k Δ t a l u : ℕ} {v : ℕ → V}


/-- The ceiling logarithm and the exact upper bound in the manuscript. -/
def ell (k Δ : ℕ) := Nat.clog 2 (2*k*Δ)
def width (k Δ : ℕ) :=
  500 * 6300^3 * (3072*k*ell k Δ)^4 * Δ^2 * (Δ+1)^24
def poly (Δ : ℕ) := 10^33*(Δ+1)^27

lemma powerCap {b : ℕ} (hb : 0 < b) (hd : 0 < Δ) (hk : 0 < k)
    (bound : 2*k*Δ ≤ 2^b) :
    large (3*k*(320*b)) Δ ≤ 2^(42*b) := by
  have kd : 2*k ≤ 2^b := (Nat.le_mul_of_pos_right _ hd).trans bound
  have dd : Δ+1 ≤ 2^b := by nlinarith
  calc
    large (3*k*(320*b)) Δ = 161280000 * ((2*k)*b) * (Δ+1)^12 := by
      unfold large small limit; ring
    _ ≤ 2^28 * (2^b*2^b) * (2^b)^12 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide)
        (Nat.mul_le_mul kd Nat.lt_two_pow_self.le)) (Nat.pow_le_pow_left dd _)
    _ = 2^(28+(b+b)+b*12) := by
      rw [Nat.pow_add _ (28+(b+b)),Nat.pow_add _ 28,Nat.pow_add _ b b,Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma fit (ht : 0 < t) (hd : 0 < Δ) : large t Δ ≤ productBound t Δ := by
  have hm : 0 < small t Δ := by unfold small limit; positivity
  have b : (Δ+1)^4 ≤ small t Δ := by
    unfold small limit
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 1500*t*((Δ+1)^4))).trans
      (by rw [pow_two ((Δ+1)^4),← Nat.mul_assoc (1500*t)]; exact Nat.le_mul_of_pos_left _ (by decide))
  have p : 0 < t*Δ^2*small t Δ := by positivity
  calc
    large t Δ = 16 * (small t Δ * (Δ+1)^4) := by unfold large; ring
    _ ≤ (1350 * (t*Δ^2*small t Δ)) * (small t Δ * small t Δ) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ b)
    _ = productBound t Δ := by unfold productBound; ring

lemma compareWidth :
    productBound (3*k*(320*ell k Δ)) Δ ≤ width k Δ := by
  let z := k^4 * (ell k Δ)^4 * Δ^2 * (Δ+1)^24
  calc
    _ = (1350 * 960^4 * 21000^3) * z := by
      unfold z productBound small limit; ring
    _ ≤ (500 * 6300^3 * 3072^4) * z := Nat.mul_le_mul_right _ (by decide)
    _ = width k Δ := by unfold z width; ring

lemma enlarge {b m n : ℕ} (h : HasBlocking G b m) (mn : m ≤ n) : HasBlocking G b n := by
  obtain ⟨p,hp,bl⟩ := h
  exact ⟨p,widen mn hp,bl⟩

theorem layeredChecked {f : V → ℕ} (hk : 0 < k) (hd : 0 < Δ)
    (deg : DegreeAtMost G Δ) (lf : Layered G f k) : HasBlocking G 6 (width k Δ) := by
  let b := ell k Δ
  have hb : 0 < b := Nat.clog_pos (by decide) (by nlinarith)
  have bd : 2*k*Δ ≤ 2^b := Nat.le_pow_clog (by decide) _
  have pt : 0 < 3*k*(320*b) := by positivity
  apply enlarge _ compareWidth
  exact layers (a := 156*b) (r := 320*b) lf (by omega) rfl hk hd deg
    (powerCap hb hd hk bd) (by omega) (by omega) (fit pt hd)

/-- A discrete comparison of a fourth power with an exponential. -/
lemma fourth (n : ℕ) : n^4 ≤ 21 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : 6 ≤ n
    · have h1 := Nat.pow_le_pow_left (show 6*(n+1) ≤ 7*n by omega) 4
      rw [Nat.mul_pow,Nat.mul_pow] at h1
      rw [pow_succ 2]
      norm_num at h1
      omega
    obtain (rfl|rfl|rfl|rfl|rfl|rfl) : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    all_goals decide

lemma planarLog (hd : 0 < Δ) : ell 3 Δ ^ 4 ≤ 256*Δ := by
  let b := ell 3 Δ
  have hb : 0 < b := Nat.clog_pos (by decide) (by omega)
  have p : 2^(b-1) < 2*3*Δ := by
    by_contra! h
    have hh : b ≤ b-1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  have e : 2^b = 2^(b-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have := fourth b
  change b ^ 4 ≤ 256*Δ
  omega

theorem polynomialEstimate (hd : 0 < Δ) : width 3 Δ ≤ poly Δ := by
  calc
    width 3 Δ = (500*6300^3*9216^4) * ((ell 3 Δ)^4 * Δ^2 * (Δ+1)^24) := by
      unfold width; ring
    _ ≤ (500*6300^3*9216^4) * ((256*Δ) * Δ^2 * (Δ+1)^24) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (planarLog hd)))
    _ = (500*6300^3*9216^4*256) * (Δ^3*(Δ+1)^24) := by ring
    _ ≤ (10^33) * ((Δ+1)^3*(Δ+1)^24) := Nat.mul_le_mul (by decide)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = poly Δ := by unfold poly; ring
end Lax420267Proofs.PolynomialSix
