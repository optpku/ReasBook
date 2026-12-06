/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_1_2_Primorial
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# `ϑ(x) = Θ(x)` (foundation of Proposition 5.1.2)

Shoup, §5.1, p.107: from Theorems 5.4, 5.5 and 5.6 one also obtains `ϑ(x) = Θ(x)`, the two-sided
order relation between Chebyshev's theta function `ϑ x = ∑_{p ≤ x} log p` and `x`. The book's `Θ`
is mathlib's `Asymptotics.IsTheta` (`f =Θ[atTop] g`), and `ϑ` is the canonical
`Chebyshev.theta`. The upper and lower estimates come from the central binomial
coefficient bounds and the contribution of higher prime powers.
-/

@[expose] public section

open Filter Asymptotics

open scoped Asymptotics

/-- A positive linear lower bound for the Chebyshev theta function, for all sufficiently large
real arguments. The contribution of prime powers beyond the first is sublinear. -/
theorem Chebyshev.eventually_log_two_div_four_mul_le_theta :
    ∀ᶠ x : ℝ in atTop, Real.log 2 / 4 * x ≤ Chebyshev.theta x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < Real.log 2 / 16 by positivity)
  have hlogSqrt : Real.log =o[atTop] Real.sqrt := by
    exact (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).congr_right
      (fun x ↦ (Real.sqrt_eq_rpow x).symm)
  have hroot := hlogSqrt.bound (show 0 < Real.log 2 / 16 by positivity)
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlog, hroot] with x hx hsmall hsmallRoot
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog0 := Real.log_nonneg hx1
  have hsqrt := Real.sqrt_nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg hlog0, id_eq, Real.norm_eq_abs, abs_of_nonneg hx0] at hsmall
  rw [Real.norm_eq_abs, abs_of_nonneg hlog0, Real.norm_eq_abs, abs_of_nonneg hsqrt] at hsmallRoot
  have hshift : Real.log (x + 2) ≤ 2 * Real.log x := by
    rw [show (2 : ℝ) * Real.log x = Real.log (x ^ (2 : ℕ)) from by
      simpa using (Real.log_pow x 2).symm]
    apply Real.log_le_log (by linarith : 0 < x + 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 1 by linarith)]
  have hrootProduct : Real.sqrt x * Real.log x ≤ Real.log 2 / 16 * x := by
    calc
      _ ≤ Real.sqrt x * (Real.log 2 / 16 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hsmallRoot hsqrt
      _ = _ := by
        rw [mul_left_comm, ← pow_two, Real.sq_sqrt hx0]
  have hlinear : Real.log 2 * 2 ≤ Real.log 2 * x :=
    mul_le_mul_of_nonneg_left hx hlog2.le
  nlinarith [Chebyshev.theta_ge' hx1]

/-- The remark of §5.1 following Theorem 5.1.4: Chebyshev's theta function satisfies
`ϑ(x) = Θ(x)`, i.e. `Chebyshev.theta =Θ[atTop] (fun x : ℝ ↦ x)`. The upper half is the strict
bound `Chebyshev.theta_lt_log4_mul` (or mathlib's `Chebyshev.theta_le_log4_mul_x`), the lower half
is `Chebyshev.theta =Ω[atTop] (fun x : ℝ ↦ x)`. -/
theorem Chebyshev.theta_isTheta_self :
    Chebyshev.theta =Θ[atTop] (fun x : ℝ ↦ x) := by
  constructor
  · apply (IsBigOWith.of_bound (c := Real.log 4) ?_).isBigO
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx,
      abs_of_nonneg (Chebyshev.theta_nonneg x)] using Chebyshev.theta_le_log4_mul_x hx
  · have hc : 0 < Real.log 2 / 4 := by have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity
    apply (IsBigOWith.of_bound (c := (Real.log 2 / 4)⁻¹) ?_).isBigO
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      Chebyshev.eventually_log_two_div_four_mul_le_theta] with x hx h
    rw [Real.norm_eq_abs, abs_of_nonneg hx, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.theta_nonneg x), inv_mul_eq_div, le_div_iff₀ hc]
    simpa only [mul_comm] using h

end
