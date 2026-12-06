/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_6_1_Abscissa

/-!
# Exercise 5.6.1 (c): products of Dirichlet series and the Dirichlet product

Source (Shoup, §5.5.2): let `a`, `b` be arithmetic functions whose absolute-convergence intervals
are `(s₀, ∞)` and `(s₀', ∞)` with `s₀, s₀' < ∞`, and let `c := a ⋆ b` be the Dirichlet product of
`a` and `b` (§2.9). Then for every `s ∈ (max(s₀, s₀'), ∞)` the series `F_c(s)` converges absolutely
and `F_a(s) · F_b(s) = F_c(s)`.

Both halves are mathlib's `ArithmeticFunction.LSeriesSummable_mul` and
`ArithmeticFunction.LSeries_mul`, which are stated directly in terms of absolute convergence of
`↗a`, `↗b`; the source's `c := a ⋆ b` is the monoid multiplication `a * b` on `ArithmeticFunction ℝ`
(Def. 2.11.2).
-/

public section

open ArithmeticFunction
open scoped LSeries.notation

namespace LSeries

/-- Convergence of the Dirichlet product series in the summable form: if `F_a` and `F_b` both
converge absolutely at `s`, then so does `F_{a ⋆ b}`, where `a ⋆ b` is the Dirichlet product
`a * b`. This is mathlib's `ArithmeticFunction.LSeriesSummable_mul`. -/
theorem dirichletSeriesSummable_mul (a b : ArithmeticFunction ℝ) {s : ℝ}
    (ha : dirichletSeriesSummable a s) (hb : dirichletSeriesSummable b s) :
    dirichletSeriesSummable (a * b) s :=
  sorry

/-- Product identity of Dirichlet series in the summable form: if `F_a` and `F_b` both converge
absolutely at `s`, then `F_a(s) · F_b(s) = F_{a ⋆ b}(s)`, where `a ⋆ b` is the Dirichlet product
`a * b`. This is mathlib's `ArithmeticFunction.LSeries_mul`. -/
theorem dirichletSeries_mul (a b : ArithmeticFunction ℝ) {s : ℝ}
    (ha : dirichletSeriesSummable a s) (hb : dirichletSeriesSummable b s) :
    dirichletSeries a s * dirichletSeries b s = dirichletSeries (a * b) s :=
  sorry

end LSeries
