/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The integrals `∫_2^x dt / (log t)^k` and their asymptotic order

For a natural exponent `k`, let `I_k(x) = ∫_2^x dt / (log t)^k`, the interval integral computed
with the totalized real logarithm. For every `k ≥ 1`, `I_k` has the leading term
`x / (log x)^k` up to an error of order `x / (log x)^(k+1)` as `x → ∞`, i.e.

  `(fun x ↦ I_k(x) - x / (log x)^k) =O[atTop] (fun x ↦ x / (log x)^k / log x)`.

The estimate follows from the derivative `d/dx (x / (log x)^k) = 1 / (log x)^k - k / (log x)^(k+1)`
and monotone bounds on the remaining error integral; that reasoning belongs to the proof and is
not a hypothesis of any statement below.
-/

@[expose] public section

open Filter
open scoped Asymptotics
open MeasureTheory

namespace PrimeIntegral

/-- The interval integral `I_k(x) = ∫_2^x dt / (log t)^k` over the real interval from `2` to `x`,
with the totalized real logarithm in the integrand. -/
noncomputable def logIntegralPow (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ k

/-- For every exponent `k ≥ 1`, the integral `I_k(x) = ∫_2^x dt / (log t)^k` equals `x / (log x)^k`
up to an error of order `x / (log x)^(k+1)` as `x → ∞`. -/
theorem logIntegralPow_asymptotic {k : ℕ} (hk : 1 ≤ k) :
    (fun x : ℝ ↦ logIntegralPow k x - x / Real.log x ^ k) =O[atTop]
      (fun x : ℝ ↦ x / (Real.log x) ^ k / Real.log x) :=
  sorry

end PrimeIntegral
