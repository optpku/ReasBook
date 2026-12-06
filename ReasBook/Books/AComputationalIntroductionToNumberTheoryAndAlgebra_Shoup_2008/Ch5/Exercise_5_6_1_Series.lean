/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LSeries.Convolution

/-!
# Exercise 5.6.1: the real-parameter Dirichlet series `F_a`

Source (Shoup, §5.5.2): for an arithmetic function `a` (a function on the positive integers),
the Dirichlet series is `F_a(s) := ∑_{n ≥ 1} a(n) / n^s`, studied here for real `s`.

The reusable mathematical owner is mathlib's complex `LSeries`, whose value
`LSeries (fun n ↦ (a n : ℂ)) (s : ℂ)` is exactly the source's `F_a(s)`. Here we expose the
source-facing real-parameter owner `LSeries.dirichletSeries` as a thin abbreviation of that complex
owner, together with the absolute-convergence predicate `LSeries.dirichletSeriesSummable` and the
part (a) monotonicity of absolute convergence in the parameter `s`.
-/

public section

open ArithmeticFunction
open scoped LSeries.notation

namespace LSeries

/-- The Dirichlet series `F_a(s) = ∑_{n ≥ 1} a(n) / n^s` of an arithmetic function
`a : ArithmeticFunction ℝ` at a real parameter `s`. It is mathlib's complex `LSeries` of the
coefficients `↗a` evaluated at `(s : ℂ)`; the source's real restriction is the parameter `s : ℝ`. -/
noncomputable def dirichletSeries (a : ArithmeticFunction ℝ) (s : ℝ) : ℂ :=
  LSeries (fun n : ℕ ↦ (a n : ℂ)) (s : ℂ)

/-- Bridge lemma for the real-parameter Dirichlet series: the value `F_a(s)` is the complex
`LSeries` of the coefficients `↗a` at `(s : ℂ)`. -/
theorem dirichletSeries_def (a : ArithmeticFunction ℝ) (s : ℝ) :
    dirichletSeries a s = LSeries (fun n : ℕ ↦ (a n : ℂ)) (s : ℂ) :=
  sorry

/-- Absolute convergence of the Dirichlet series `F_a` at a real parameter `s`, i.e. summability
of the family `n ↦ a(n) / n^s`. It is mathlib's `LSeriesSummable` for the coefficients `↗a` at
`(s : ℂ)`, which is precisely absolute convergence of the term family. -/
def dirichletSeriesSummable (a : ArithmeticFunction ℝ) (s : ℝ) : Prop :=
  LSeriesSummable (fun n : ℕ ↦ (a n : ℂ)) (s : ℂ)

/-- Bridge lemma for the real-parameter Dirichlet series: the absolute-convergence predicate
`dirichletSeriesSummable` is membership in mathlib's `LSeriesSummable` for the coefficients `↗a` at
`(s : ℂ)`. -/
theorem dirichletSeriesSummable_iff (a : ArithmeticFunction ℝ) (s : ℝ) :
    dirichletSeriesSummable a s ↔ LSeriesSummable (fun n : ℕ ↦ (a n : ℂ)) (s : ℂ) :=
  sorry

/-- Upward-closure of absolute convergence for the real-parameter Dirichlet series: if `F_a`
converges absolutely at some real `s`, then it converges absolutely at every real `s' ≥ s`. Here
mathlib's `LSeriesSummable.of_re_le_re` after coercing `s ≤ s'` to `(s : ℂ).re ≤ (s' : ℂ).re`. -/
theorem dirichletSeriesSummable_of_re_le (a : ArithmeticFunction ℝ) {s s' : ℝ}
    (h : dirichletSeriesSummable a s) (hs : s ≤ s') : dirichletSeriesSummable a s' :=
  sorry

end LSeries
