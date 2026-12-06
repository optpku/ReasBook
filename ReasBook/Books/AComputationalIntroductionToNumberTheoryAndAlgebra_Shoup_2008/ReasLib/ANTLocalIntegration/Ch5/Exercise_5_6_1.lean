/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_6_1_Series
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_6_1_Abscissa
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_6_1_Product

/-!
# Exercise 5.6.1: the Dirichlet series `F_a(s) = ∑ a(n) / n^s` and its absolute convergence

Source (Shoup, §5.5.2, Exercise 5.23): for an arithmetic function `a` on the positive integers,
`F_a(s) := ∑_{n ≥ 1} a(n) / n^s`, considered for real `s`. The exercise proves:
(a) absolute convergence at some real `s` implies absolute convergence for all `s' ≥ s`;
(b) there is an interval of absolute convergence `(s₀, ∞)` (allowing `s₀ = -∞` and `s₀ = ∞`) with
absolute convergence for `s > s₀` and non-convergence for `s < s₀`;
(c) if `F_a`, `F_b` have intervals `(s₀, ∞)`, `(s₀', ∞)` with finite endpoints and `c := a ⋆ b` is
the Dirichlet product, then for `s > max(s₀, s₀')` the series `F_c(s)` converges absolutely and
`F_a(s) · F_b(s) = F_c(s)`.

The reusable mathematical owners live in mathlib: the complex `LSeries`/`LSeriesSummable`, the
extended-real abscissa `LSeries.abscissaOfAbsConv`, and `ArithmeticFunction.LSeries_mul`. The
source-facing real-parameter layer `LSeries.dirichletSeries` (the source's `F_a`),
`LSeries.dirichletSeriesSummable`, and `LSeries.dirichletSeries.abscissa` are defined in the
sibling role modules `Ch5/Exercise_5_6_1_Series.lean`, `Ch5/Exercise_5_6_1_Abscissa.lean`, and
`Ch5/Exercise_5_6_1_Product.lean`. The entries below restate the exercise's clauses directly.
-/

public section

open ArithmeticFunction
open scoped LSeries.notation

namespace LSeries

/-- Exercise 5.6.1 (1): if the Dirichlet series `F_a` converges absolutely for some real `s`, then
it converges absolutely for every real `s' ≥ s`. `F_a` is `LSeries.dirichletSeries a` and absolute
convergence is `LSeries.dirichletSeriesSummable a`. -/
theorem dirichletSeriesSummable_of_le (a : ArithmeticFunction ℝ) {s s' : ℝ}
    (h : dirichletSeriesSummable a s) (hs : s ≤ s') : dirichletSeriesSummable a s' :=
  sorry

/-- Exercise 5.6.1 (2): the interval of absolute convergence of `F_a` is `(s₀, ∞)` with endpoint
`s₀ = LSeries.dirichletSeries.abscissa a` (an `EReal`, so `s₀ = -∞` and `s₀ = ∞` are allowed), and
`F_a(s)` converges absolutely precisely for `s > s₀`: for `s₀ < (s : EReal)`,
`F_a(s) = LSeries.dirichletSeries a s` converges absolutely. This is the convergence half of the
source's dichotomy, via `LSeries.dirichletSeriesSummable_of_abscissa_lt`. -/
theorem dirichletSeriesSummable_of_abscissa_lt (a : ArithmeticFunction ℝ) {s : ℝ}
    (h : dirichletSeries.abscissa a < (s : EReal)) : dirichletSeriesSummable a s :=
  sorry

/-- Exercise 5.6.1 (3): the non-convergence half of the dichotomy: with `s₀` the abscissa of
absolute convergence `LSeries.dirichletSeries.abscissa a`, for `s < s₀` the series
`F_a(s) = LSeries.dirichletSeries a s` does not converge absolutely. Via
`LSeries.not_dirichletSeriesSummable_of_lt_abscissa`. -/
theorem not_dirichletSeriesSummable_of_lt_abscissa (a : ArithmeticFunction ℝ) {s : ℝ}
    (h : (s : EReal) < dirichletSeries.abscissa a) : ¬ dirichletSeriesSummable a s :=
  sorry

/-- Exercise 5.6.1 (4), convergence clause: let `a`, `b` be arithmetic functions with
`s₀ := LSeries.dirichletSeries.abscissa a` and `s₀' := LSeries.dirichletSeries.abscissa b`, and let
`c := a ⋆ b` be the Dirichlet product `a * b`. Then for every real `s > max(s₀, s₀')` the series
`F_c(s)` converges absolutely. -/
theorem dirichletSeriesSummable_mul_of_abscissa_lt (a b : ArithmeticFunction ℝ) {s : ℝ}
    (ha : dirichletSeries.abscissa a < (s : EReal))
    (hb : dirichletSeries.abscissa b < (s : EReal)) :
    dirichletSeriesSummable (a * b) s :=
  sorry

/-- Exercise 5.6.1 (5), product-identity clause: with `c := a ⋆ b` the Dirichlet product of `a`
and `b`, for every real `s > max(s₀, s₀')` (where `s₀`, `s₀'` are the abscissas of absolute
convergence of `F_a`, `F_b`) one has `F_a(s) · F_b(s) = F_c(s)`, i.e.
`LSeries.dirichletSeries a s * LSeries.dirichletSeries b s = LSeries.dirichletSeries (a * b) s`. -/
theorem dirichletSeries_mul_of_abscissa_lt (a b : ArithmeticFunction ℝ) {s : ℝ}
    (ha : dirichletSeries.abscissa a < (s : EReal))
    (hb : dirichletSeries.abscissa b < (s : EReal)) :
    dirichletSeries a s * dirichletSeries b s = dirichletSeries (a * b) s :=
  sorry

/-- Companion bound (not a source clause): the abscissa of absolute convergence of the Dirichlet
product `a ⋆ b` is at most the maximum of the abscissas of `a` and `b`, i.e.
`s₀^{a ⋆ b} ≤ max(s₀^a, s₀^b)`. This is mathlib's
`LSeries.abscissaOfAbsConv_convolution_le` transported to the real-parameter abscissa
`LSeries.dirichletSeries.abscissa`; it is the true direction of the `max`-level comparison (the
reverse inequality is false in general). -/
theorem dirichletSeries.abscissa_mul_le_max (a b : ArithmeticFunction ℝ) :
    dirichletSeries.abscissa (a * b) ≤
      max (dirichletSeries.abscissa a) (dirichletSeries.abscissa b) :=
  sorry

end LSeries
