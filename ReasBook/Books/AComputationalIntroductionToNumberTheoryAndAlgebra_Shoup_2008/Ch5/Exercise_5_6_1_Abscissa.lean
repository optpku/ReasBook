/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_6_1_Series

/-!
# Exercise 5.6.1 (b): the interval of absolute convergence `(s₀, ∞)`

Source (Shoup, §5.5.2): by part (a), for any arithmetic function `a` there is an interval `(s₀, ∞)`
of absolute convergence of `F_a`, allowing `s₀ = -∞` and `s₀ = ∞`, such that `F_a(s)` converges
absolutely for `s > s₀` and does not converge absolutely for `s < s₀`.

The canonical owner of the endpoint `s₀` is mathlib's `LSeries.abscissaOfAbsConv : EReal`, which
already ranges over `-∞`/`∞` and satisfies exactly the two halves of the source statement. Here we
expose the source-facing reading `LSeries.dirichletSeries.abscissa`, together with the two
dichotomy lemmas expressing the convergence region and its complement.
-/

public section

open ArithmeticFunction
open scoped LSeries.notation

namespace LSeries

/-- The abscissa of absolute convergence `s₀` of `F_a`, as an extended real `EReal` (so
`s₀ = -∞` and `s₀ = ∞` are permitted, as in the source). It is mathlib's `LSeries.abscissaOfAbsConv`
for the coefficients `↗a`. -/
noncomputable def dirichletSeries.abscissa (a : ArithmeticFunction ℝ) : EReal :=
  abscissaOfAbsConv (fun n : ℕ ↦ (a n : ℂ))

/-- Bridge lemma for the real-parameter Dirichlet series: the abscissa `s₀` of `F_a` is the
extended-real infimum `LSeries.abscissaOfAbsConv` of the absolute-convergence half-plane. -/
theorem dirichletSeries.abscissa_def (a : ArithmeticFunction ℝ) :
    dirichletSeries.abscissa a = abscissaOfAbsConv (fun n : ℕ ↦ (a n : ℂ)) :=
  sorry

/-- Convergence half of the absolute-convergence dichotomy for the real-parameter Dirichlet
series: for `s > s₀` the series `F_a(s)` converges absolutely. In terms of the abscissa owner this
is `s₀ < (s : EReal) ⇒ dirichletSeriesSummable a s`, mathlib's
`LSeriesSummable_of_abscissaOfAbsConv_lt_re`. -/
theorem dirichletSeriesSummable_of_abscissa_lt_re (a : ArithmeticFunction ℝ) {s : ℝ}
    (h : dirichletSeries.abscissa a < (s : EReal)) : dirichletSeriesSummable a s :=
  sorry

/-- Non-convergence half of the absolute-convergence dichotomy for the real-parameter Dirichlet
series: for `s < s₀` the series `F_a(s)` does not converge absolutely. In terms of the abscissa
owner this is `(s : EReal) < s₀ ⇒ ¬ dirichletSeriesSummable a s`, mathlib's
`LSeriesSummable.abscissaOfAbsConv_le` in contrapositive form. -/
theorem not_dirichletSeriesSummable_of_re_lt_abscissa (a : ArithmeticFunction ℝ) {s : ℝ}
    (h : (s : EReal) < dirichletSeries.abscissa a) : ¬ dirichletSeriesSummable a s :=
  sorry

end LSeries
