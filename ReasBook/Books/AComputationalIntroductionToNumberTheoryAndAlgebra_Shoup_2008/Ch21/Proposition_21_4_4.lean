/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_4_PiecewiseContinuous
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_4_7
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Proposition 21.4.4: piecewise continuous functions are bounded, with a bounded integral

Shoup, Appendix A4: if `f` is piece-wise continuous on `[a, b]`, then `f` is bounded on `[a, b]`:
there is `M > 0` with `|f t| ≤ M` for every `t ∈ [a, b]`. Consequently
`|∫_a^b f(t) dt| ≤ M (b - a)`.

The two independent conclusions are stated separately, with the integral estimate as the labeled
main entry. Boundedness glues the compact-interval bounds on the finitely many pieces of the
partition witnessing `PiecewiseContinuousOn`; the integral estimate then specializes mathlib's
constant-bound interval-integral estimate to the bound chosen by `PiecewiseContinuousOn.bounded`.
The predicate `PiecewiseContinuousOn` is owned by `Ch21.Definition_21_4_4_PiecewiseContinuous`, and
integrability of its restrictions by `Ch21.Remark_21_4_7`.
-/

public section

/-- Proposition 21.4.4 (1): a real-valued function piecewise continuous on `[a, b]` is
bounded there by a positive constant `M`, meaning `|f t| ≤ M` for all `t ∈ [a, b]`. -/
theorem PiecewiseContinuousOn.bounded (f : ℝ → ℝ) {a b : ℝ}
    (h : PiecewiseContinuousOn f a b) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc a b, |f t| ≤ M := sorry

/-- Proposition 21.4.4 (2): if `f` is piece-wise continuous on `[a, b]` with `a ≤ b`, then there
exists a positive `M` bounding `|f t|` on `[a, b]` for which
`|∫_a^b f(t) dt| ≤ M (b - a)`. -/
theorem PiecewiseContinuousOn.integral_abs_le (f : ℝ → ℝ) {a b : ℝ}
    (h : PiecewiseContinuousOn f a b) (ha : a ≤ b) :
    ∃ M : ℝ, 0 < M ∧ (∀ t ∈ Set.Icc a b, |f t| ≤ M) ∧
      |∫ t in a..b, f t| ≤ M * (b - a) := sorry

end
