/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Proposition_5_1_2_Theta
import Mathlib.Tactic.Positivity

/-!
# Theorem 5.1.1: Chebyshev's theorem, `π(x) = Θ(x / log x)`

Source (Shoup, §5.1, Theorem 5.1, Chebyshev's theorem): the prime-counting function `π(x)`,
the number of primes up to and including the real number `x ≥ 0`, satisfies
`π(x) = Θ(x / log x)`, where `Θ` is the two-sided asymptotic order of §3.1 as `x → ∞`.

This module is the reusable foundation of that result. The book's `π(x)` is the chapter's
canonical real-indexed prime count `Nat.primeCountingReal` (mathlib's `Nat.primeCounting`
read at `⌊x⌋₊`, owned by `Ch5.Notation_5_1_1`), and the book's `Θ` is mathlib's
`Asymptotics.IsTheta`, written `f =Θ[atTop] g`. The main theorem
`primeCountingReal_isTheta_div_log` is the two-sided order statement; the one-sided
`Asymptotics.IsBigO` projections, and the explicit-constant estimate follow from it. The right-hand side `x / log x` is written inline as
`fun x : ℝ ↦ x / Real.log x`, the form already used throughout §5.1.

The declarations use the qualified mathlib names `Asymptotics.IsTheta`, `Asymptotics.IsBigO`,
and `Asymptotics.IsBigOWith`; no item-local notation is introduced.
-/

@[expose] public section

open Filter Real Topology

open scoped Asymptotics

namespace Nat

private theorem primeCountingReal_bound_upper :
    Asymptotics.IsBigOWith (Real.log 4 + 1) atTop
      (fun x : ℝ ↦ (primeCountingReal x : ℝ)) (fun x : ℝ ↦ x / Real.log x) := by
  refine Asymptotics.IsBigOWith.of_bound ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Chebyshev.eventually_primeCounting_le (ε := 1) one_pos] with x hx h
  have hlog : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
  have hdiv : 0 ≤ x / Real.log x := div_nonneg (le_trans (by norm_num) hx) hlog.le
  change ‖(primeCountingReal x : ℝ)‖ ≤ _ * ‖x / Real.log x‖
  rw [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (primeCountingReal x : ℝ) by positivity),
    Real.norm_eq_abs, abs_of_nonneg hdiv]
  simpa only [primeCountingReal, mul_div_assoc] using h

/-- Theorem 5.1.1: Chebyshev's theorem, `π(x) = Θ(x / log x)`. The book's `π(x)` is the chapter's
canonical real-indexed prime count `primeCountingReal`, the number of primes up to and including
the real `x ≥ 0`, and the book's `Θ` is the two-sided asymptotic order of §3.1, so this reads as
`(fun x : ℝ ↦ (primeCountingReal x : ℝ)) =Θ[atTop] (fun x : ℝ ↦ x / log x)` as `x → ∞`. -/
theorem primeCountingReal_isTheta_div_log :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := by
  constructor
  · exact primeCountingReal_bound_upper.isBigO
  · have hc : 0 < Real.log 2 / 4 := by
      have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      positivity
    apply (Asymptotics.IsBigOWith.of_bound (c := (Real.log 2 / 4)⁻¹) ?_).isBigO
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      Chebyshev.eventually_log_two_div_four_mul_le_theta] with x hx h
    have hlog : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num) hx)
    have hdiv : 0 ≤ x / Real.log x := div_nonneg (le_trans (by norm_num) hx) hlog.le
    change ‖x / Real.log x‖ ≤ (Real.log 2 / 4)⁻¹ * ‖(primeCountingReal x : ℝ)‖
    rw [Real.norm_eq_abs, abs_of_nonneg hdiv, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (primeCountingReal x : ℝ) by positivity),
      inv_mul_eq_div, le_div_iff₀ hc]
    have hPi := (Chebyshev.theta_le_pi_mul_log' x)
    change _ ≤ (primeCountingReal x : ℝ) * Real.log x at hPi
    rw [mul_comm (x / Real.log x), ← mul_div_assoc, div_le_iff₀ hlog]
    exact h.trans hPi

/-- Projection of Theorem 5.1.1 onto its upper-order half: the prime count is `O(x / log x)`, i.e.
`π(x) ≤ C · x / log x` for some constant `C ≥ 0` and all sufficiently large `x`. -/
theorem primeCountingReal_isBigO_div_log :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
      (fun x : ℝ ↦ x / Real.log x) := primeCountingReal_isTheta_div_log.1

/-- Projection of Theorem 5.1.1 onto its lower-order half: `x / log x` is `O(π(x))`, the direction
asserting that the prime count is not asymptotically smaller than `x / log x`. -/
theorem primeCountingReal_isBigO_of_div_log :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ x / Real.log x)
      (fun x : ℝ ↦ (primeCountingReal x : ℝ)) := primeCountingReal_isTheta_div_log.2

/-- Theorem 5.1.1 in explicit-constant form: the prime count is eventually bounded by
`C · x / log x` for some positive real constant `C`, the usable numeric reading of the
upper-order half of the `Θ` statement. -/
theorem primeCountingReal_le_const_mul_div_log :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun x : ℝ ↦ (primeCountingReal x : ℝ))
        (fun x : ℝ ↦ x / Real.log x) := ⟨_, add_pos (Real.log_pos (show (1 : ℝ) < 4 by norm_num)) one_pos, primeCountingReal_bound_upper⟩

end Nat
