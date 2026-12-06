/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_4_PiecewiseContinuous

/-!
# Remark 21.4.7: the integral of a piecewise continuous function

Shoup, Appendix A4, immediately after Definition 21.4.4: if `f` is piece-wise continuous on
`[a, b]`, witnessed by `a = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = b` and local pieces `f₁, …, f_k` continuous on
`[x_{i-1}, x_i]` and agreeing with `f` on `(x_{i-1}, x_i)`, then

* `f` is integrable on `[a, b]`; and
* `∫_a^b f(t) dt = ∑_{i=1}^k ∫_{x_{i-1}}^{x_i} fᵢ(t) dt`.

The equality is the canonical mathlib additivity identity
`intervalIntegral.sum_integral_adjacent_intervals` restricted to a monotone finite partition; the
integrability part glues the per-piece `ContinuousOn.integrableOn_Icc` facts across the finitely
many subintervals. The source's closing sentence — that one may *define* the left-hand side to be
the right-hand side — is a modelling remark about the Riemann integral; it is not formalized here,
since the left-hand side is mathlib's canonical interval integral and the right-hand side is a
finite sum. The predicate `PiecewiseContinuousOn` used below is owned by
`Ch21.Definition_21_4_4_PiecewiseContinuous`.
-/

public section

open MeasureTheory

/-- Remark 21.4.7 (general partition form): for a monotone finite partition
`a = p 0 ≤ ⋯ ≤ p (Fin.last k) = b` of `[a, b]`, a family of interval-integrable pieces `gᵢ`, and a
function `f` agreeing with `gᵢ` on the open subinterval `(p i.castSucc, p i.succ)`, the integral of
`f` over `[a, b]` is the sum of the integrals of the pieces over the subintervals:

`∫_a^b f = ∑ i, ∫_{p i.castSucc}^{p i.succ} gᵢ`.

This is the source's identity `∫_a^b f = ∑_{i=1}^k ∫_{x_{i-1}}^{x_i} fᵢ` with the partition
`x` and the pieces `fᵢ` kept explicit. It is a thin bridge to the canonical
`intervalIntegral.sum_integral_adjacent_intervals`, using that each piece `gᵢ` agrees with `f` on
`(p i.castSucc, p i.succ)` and that the finitely many breakpoints are null. -/
theorem integral_eq_sum_of_partition (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) (p : Fin (k + 1) → ℝ)
    (g : Fin k → ℝ → ℝ) (h0 : p 0 = a) (hlast : p (Fin.last k) = b) (hmono : Monotone p)
    (hint : ∀ i : Fin k, IntervalIntegrable (g i) volume (p i.castSucc) (p i.succ))
    (heq : ∀ i : Fin k, Set.EqOn f (g i) (Set.Ioo (p i.castSucc) (p i.succ))) :
    (∫ t in a..b, f t) = ∑ i : Fin k, ∫ t in p i.castSucc..p i.succ, g i t := sorry

/-- Remark 21.4.7 (clause (ii)), specialized to `PiecewiseContinuousOn`: if `f` is piecewise
continuous on `[a, b]`, then there are breakpoints `a = x₀ ≤ ⋯ ≤ x_k = b` and continuous pieces `fᵢ`
agreeing with `f` on `(x_{i-1}, x_i)` for which
`∫_a^b f = ∑_{i=1}^k ∫_{x_{i-1}}^{x_i} fᵢ`.

This is the source's literal equality
`∫_a^b f(t) dt = ∑_{i=1}^k ∫_{x_{i-1}}^{x_i} fᵢ(t) dt`, with the partition witness and the identity
exposed together. -/
theorem PiecewiseContinuousOn.integral_eq_sum (f : ℝ → ℝ) {a b : ℝ}
    (h : PiecewiseContinuousOn f a b) :
    ∃ (k : ℕ) (x : Fin (k + 1) → ℝ) (g : Fin k → ℝ → ℝ),
      x 0 = a ∧ x (Fin.last k) = b ∧ Monotone x ∧
        (∀ i : Fin k, ContinuousOn (g i) (Set.Icc (x i.castSucc) (x i.succ)) ∧
          Set.EqOn f (g i) (Set.Ioo (x i.castSucc) (x i.succ))) ∧
        (∫ t in a..b, f t) = ∑ i : Fin k, ∫ t in x i.castSucc..x i.succ, g i t := sorry

/-- Remark 21.4.7 (clause (i)): "In this case, `f` is integrable on `[a, b]`". A function piecewise
continuous on `[a, b]` is Lebesgue-integrable there, by gluing the per-piece
`ContinuousOn.integrableOn_Icc` facts over the finitely many subintervals of the partition (the
breakpoints are null). -/
theorem PiecewiseContinuousOn.integrableOn_Icc (f : ℝ → ℝ) {a b : ℝ}
    (h : PiecewiseContinuousOn f a b) : IntegrableOn f (Set.Icc a b) volume := sorry

/-- Remark 21.4.7 (clause (i)), interval-integral form: a function piecewise continuous on
`[a, b]` is interval-integrable over `a..b`, so the notation `∫ t in a..b, f t` is well defined.
Thin companion of `PiecewiseContinuousOn.integrableOn_Icc` through
`intervalIntegrable_iff`. -/
theorem PiecewiseContinuousOn.intervalIntegrable (f : ℝ → ℝ) {a b : ℝ}
    (h : PiecewiseContinuousOn f a b) : IntervalIntegrable f volume a b := sorry

-- Canonical mathlib API underlying this remark: the finite-partition additivity identity, its
-- two-term base case, and the interval/set-integral bridge, together with the per-piece source of
-- integrability. Reused through the statements above, not re-aliased.
#check @intervalIntegral.sum_integral_adjacent_intervals
#check @intervalIntegral.integral_add_adjacent_intervals
#check @intervalIntegrable_iff
#check @ContinuousOn.integrableOn_Icc

end
