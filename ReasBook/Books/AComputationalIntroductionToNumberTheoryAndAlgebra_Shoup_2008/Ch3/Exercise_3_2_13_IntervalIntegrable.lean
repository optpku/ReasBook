/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Interval integrability on a tail `[a, ∞)`

This module is the reusable foundation for `Ch3/Exercise_3_2_13.lean` (source Exercise 3.13, in the
chapter's §3.1 treatment of asymptotic notation) and, prospectively, for the parallel
Exercise 3.15.

The source's standing regularity hypothesis is that `f` (and `g`) is *piece-wise continuous on
`[a, ∞)`*: per §A4, `f` is piece-wise continuous on `[a, ∞)` when for every `b ≥ a` it is
piece-wise continuous on the closed interval `[a, b]`, in which case `∫_a^b f` exists. The exact
mathematical content of that hypothesis used by the exercise is the existence of the definite
integrals `∫_a^x f` and `∫_a^x g` for all `x ≥ a`, i.e. that `f` and `g` are interval
integrable on every tail interval `[a, b]` with `b ≥ a`. That minimal regularity is owned here as
the `Prop`-valued predicate `Asymptotics.IntervalIntegrableOnTail`.

Piece-wise continuity is genuinely stronger than interval integrability (the §A4 partition
definition allows finitely many continuous pieces), so this predicate is the honest weakest
regularity the exercise needs rather than a naming-equivalent stand-in. The bridge
`IntervalIntegrableOnTail.of_continuousOn` records that a function continuous on each `[a, b]`,
`b ≥ a`, is covered, matching the §A4 continuous-piece case through mathlib's
`ContinuousOn.intervalIntegrable`.
-/

open MeasureTheory

namespace Asymptotics

public section

/-- The source's regularity hypothesis "`f` is piece-wise continuous on `[a, ∞)`" (§A4),
expressed
as its exact consequence: `f` is interval integrable on every tail interval `[a, b]` with `b ≥ a`,
so that `∫_a^x f` and `∫_a^x f` exist for all `x ≥ a`. This is the weakest regularity used by
the
source exercise; §A4 piece-wise continuity implies it via `IntegrableOn` on each `[a, b]`. -/
def IntervalIntegrableOnTail (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ b, a ≤ b → IntervalIntegrable f volume a b

/-- The defining unfolding of `IntervalIntegrableOnTail`: `f` is interval integrable on every tail
interval `[a, b]` with `b ≥ a`. -/
theorem intervalIntegrableOnTail_iff (f : ℝ → ℝ) (a : ℝ) :
    IntervalIntegrableOnTail f a ↔ ∀ b, a ≤ b → IntervalIntegrable f volume a b :=
  sorry

/-- Restricting an integrable tail to a later starting point preserves integrability. -/
theorem IntervalIntegrableOnTail.mono {f : ℝ → ℝ} {a a' : ℝ} (ha : a ≤ a')
    (h : IntervalIntegrableOnTail f a) : IntervalIntegrableOnTail f a' :=
  sorry

/-- The finite-partition definition of piecewise continuity in the source appendix.
At each break point the value of `f` itself need not equal either continuous extension. -/
def SourcePiecewiseContinuous (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (n : ℕ) (points : Fin (n + 1) → ℝ),
    points 0 = a ∧ points (Fin.last n) = b ∧ Monotone points ∧
      ∀ i : Fin n, ∃ extension : ℝ → ℝ,
        ContinuousOn extension (Set.Icc (points i.castSucc) (points i.succ)) ∧
        Set.EqOn extension f (Set.Ioo (points i.castSucc) (points i.succ))

def SourcePiecewiseContinuousOnTail (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ b, a ≤ b → SourcePiecewiseContinuous f a b

theorem SourcePiecewiseContinuousOnTail.intervalIntegrable {f : ℝ → ℝ} {a : ℝ}
    (h : SourcePiecewiseContinuousOnTail f a) : IntervalIntegrableOnTail f a :=
  sorry

/-- The §A4 continuous-piece bridge: if `f` is continuous on each closed interval `[a, b]` with
`b ≥ a`, then `f` is interval integrable on every such tail interval. This is the case of §A4
piece-wise continuity given by a single continuous piece on each `[a, b]`, obtained from mathlib's
`ContinuousOn.intervalIntegrable`. -/
theorem IntervalIntegrableOnTail.of_continuousOn {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ b, a ≤ b → ContinuousOn f (Set.Icc a b)) : IntervalIntegrableOnTail f a :=
  sorry

end

end Asymptotics
