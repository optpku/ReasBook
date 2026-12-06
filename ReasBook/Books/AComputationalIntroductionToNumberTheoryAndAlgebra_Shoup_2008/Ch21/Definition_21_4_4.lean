/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_4_PiecewiseContinuous

/-!
# Definition 21.4.4: piecewise continuous functions on `[a, b]`

Shoup, Appendix A4 ("Integrating piece-wise continuous functions"): while introductory texts
usually treat only continuous integrands, "the Riemann integral is well defined for much broader
classes of functions". For this text it is convenient and sufficient to work with integrands that
are *piece-wise continuous* on `[a, b]`: there exist real numbers `a = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = b` and
functions `f₁, …, f_k` such that each `fᵢ` is continuous on the closed interval `[x_{i-1}, x_i]` and
agrees with `f` on the open interval `(x_{i-1}, x_i)`.

The general owner `PiecewiseContinuousOn` (codomain an arbitrary topological space) and its
companion API live in the directly importable foundation module
`Ch21.Definition_21_4_4_PiecewiseContinuous`. This file holds the labeled source-facing entry
`piecewiseContinuousOn_iff_real`, spelling out the source's exact existence clause for a real-valued
`f : ℝ → ℝ`.
-/

public section

/-- Definition 21.4.4: a real-valued `f : ℝ → ℝ` is piecewise continuous on `[a, b]` exactly when
there exist `k : ℕ`, real numbers `x₀, …, x_k` with `a = x₀ ≤ x₁ ≤ ⋯ ≤ x_k = b`, and functions
`f₁, …, f_k` such that each `fᵢ` is continuous on the closed interval `[x_{i-1}, x_i]` and agrees
with `f` on the open interval `(x_{i-1}, x_i)`.

Here the breakpoints are `x : Fin (k + 1) → ℝ` with `x 0 = a`, `x (Fin.last k) = b` and
`Monotone x`, and the piece functions are the `g`'s attached to the subinterval indexed by
`i : Fin k` with endpoints `x i.castSucc` and `x i.succ`. -/
theorem piecewiseContinuousOn_iff_real (f : ℝ → ℝ) (a b : ℝ) :
    PiecewiseContinuousOn f a b ↔
      ∃ (k : ℕ) (x : Fin (k + 1) → ℝ),
        x 0 = a ∧ x (Fin.last k) = b ∧ Monotone x ∧
          ∀ i : Fin k, ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc (x i.castSucc) (x i.succ)) ∧
            Set.EqOn f g (Set.Ioo (x i.castSucc) (x i.succ)) := sorry

-- Canonical mathlib API underlying Definition 21.4.4: the interval endpoints `Set.Icc`/`Set.Ioo`
-- and the two notions the source definition is built from — continuity on a set `ContinuousOn` and
-- agreement on a set `Set.EqOn` — together with the source-justified downstream consequence that a
-- function continuous on `[a, b]` is interval-integrable there.
#check Set.Icc
#check Set.Ioo
#check ContinuousOn
#check @Set.EqOn
#check ContinuousOn.integrableOn_Icc

end
