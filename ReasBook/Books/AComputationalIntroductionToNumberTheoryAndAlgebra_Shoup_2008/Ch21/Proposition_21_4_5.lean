/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Definition_21_4_4_PiecewiseContinuous
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# Proposition 21.4.5: estimating sums by integrals

Shoup, Appendix A5: if `f : ℝ → ℝ` is (at least) piecewise continuous and monotone on the closed
interval between the integers `a ≤ b`, then the included-endpoint sum of `f` differs from
`∫ x in (a : ℝ)..(b : ℝ), f x` by at most the range of the endpoint values:
`min (f a) (f b) ≤ ∑ i ∈ Finset.Icc a b, f i - ∫ x in (a : ℝ)..(b : ℝ), f x ≤ max (f a) (f b)`.

The finite sum is `Finset.Icc a b`, so the degenerate case `a = b` is the single term `f a` minus
a vanishing integral. Monotonicity is the disjunction of `MonotoneOn f (Set.Icc (a : ℝ) (b : ℝ))`
and `AntitoneOn f (Set.Icc (a : ℝ) (b : ℝ))`. The monotone branch is compared with the left-endpoint
staircase `∑ i ∈ Finset.Ico a b, f i` and the antitone branch with the right-endpoint staircase
`∑ i ∈ Finset.Ico a b, f (i + 1)`; both share the term `f b`, which is what makes the endpoint
estimates of this proposition hold.

The reusable generic estimates against arbitrary bounds `C ≤ f a, f b` and `f a, f b ≤ D` are
stated separately. Only the resulting theorems remain deferred in this statement stage.
-/

public section

/-- The pivot-free monotonicity hypothesis of Proposition 21.4.5 on the whole closed interval:
`f` is either nondecreasing or nonincreasing on `[a, b]`. -/
def MonotoneOrAntitoneOnIcc (f : ℝ → ℝ) (a b : ℤ) : Prop :=
  MonotoneOn f (Set.Icc (a : ℝ) (b : ℝ)) ∨ AntitoneOn f (Set.Icc (a : ℝ) (b : ℝ))

/-- Unfolding specification of `MonotoneOrAntitoneOnIcc` as the disjunction of `MonotoneOn` and
`AntitoneOn` on the real closed interval `[a, b]`. -/
theorem monotoneOrAntitoneOnIcc_iff (f : ℝ → ℝ) (a b : ℤ) :
    MonotoneOrAntitoneOnIcc f a b ↔
      MonotoneOn f (Set.Icc (a : ℝ) (b : ℝ)) ∨ AntitoneOn f (Set.Icc (a : ℝ) (b : ℝ)) := sorry

/-- The term `f b` is shared by the included-endpoint sum `∑ i ∈ Finset.Icc a b` and the
right-endpoint staircase `∑ i ∈ Finset.Ico a b, f (i + 1)`. -/
theorem sum_Icc_eq_sum_Ico_succ (f : ℝ → ℝ) {a b : ℤ} (h : a ≤ b) :
    (∑ i ∈ Finset.Icc a b, f (i : ℝ)) = f a + (∑ i ∈ Finset.Ico a b, f ((i + 1 : ℤ) : ℝ)) := sorry

/-- Proposition 21.4.5 (1): for `f : ℝ → ℝ` piecewise continuous and monotone on the closed
interval between the integers `a ≤ b`, the included-endpoint sum of `f` exceeds the integral
`∫ x in (a : ℝ)..(b : ℝ), f x` by at least `min (f a) (f b)`. -/
theorem PiecewiseContinuousOn.min_le_integral_sub_sum_bounds (f : ℝ → ℝ) (a b : ℤ) (hl : a ≤ b)
    (hpc : PiecewiseContinuousOn f (a : ℝ) (b : ℝ)) (hmon : MonotoneOrAntitoneOnIcc f a b) :
    min (f a) (f b) ≤ (∑ i ∈ Finset.Icc a b, f (i : ℝ)) - ∫ x in (a : ℝ)..(b : ℝ), f x := sorry

/-- Proposition 21.4.5 (2): for `f : ℝ → ℝ` piecewise continuous and monotone on the closed
interval between the integers `a ≤ b`, the included-endpoint sum of `f` exceeds the integral
`∫ x in (a : ℝ)..(b : ℝ), f x` by at most `max (f a) (f b)`. -/
theorem PiecewiseContinuousOn.integral_sub_sum_bounds_le_max (f : ℝ → ℝ) (a b : ℤ) (hl : a ≤ b)
    (hpc : PiecewiseContinuousOn f (a : ℝ) (b : ℝ)) (hmon : MonotoneOrAntitoneOnIcc f a b) :
    (∑ i ∈ Finset.Icc a b, f (i : ℝ)) - ∫ x in (a : ℝ)..(b : ℝ), f x ≤ max (f a) (f b) := sorry

/-- The included-endpoint sum minus the integral is at least any real number `C` that is at most
both endpoint values `f a` and `f b`, for `f : ℝ → ℝ` piecewise continuous and monotone on
`[a, b]` with `a ≤ b`. -/
theorem PiecewiseContinuousOn.lowerBound_le_integral_sub_sum (f : ℝ → ℝ) (a b : ℤ) (hl : a ≤ b)
    (hpc : PiecewiseContinuousOn f (a : ℝ) (b : ℝ)) (hmon : MonotoneOrAntitoneOnIcc f a b)
    (C : ℝ) (ha : C ≤ f a) (hb : C ≤ f b) :
    C ≤ (∑ i ∈ Finset.Icc a b, f (i : ℝ)) - ∫ x in (a : ℝ)..(b : ℝ), f x := sorry

/-- The included-endpoint sum minus the integral is at most any real number `D` that is at least
both endpoint values `f a` and `f b`, for `f : ℝ → ℝ` piecewise continuous and monotone on
`[a, b]` with `a ≤ b`. -/
theorem PiecewiseContinuousOn.integral_sub_sum_le_upperBound (f : ℝ → ℝ) (a b : ℤ) (hl : a ≤ b)
    (hpc : PiecewiseContinuousOn f (a : ℝ) (b : ℝ)) (hmon : MonotoneOrAntitoneOnIcc f a b)
    (D : ℝ) (ha : f a ≤ D) (hb : f b ≤ D) :
    (∑ i ∈ Finset.Icc a b, f (i : ℝ)) - ∫ x in (a : ℝ)..(b : ℝ), f x ≤ D := sorry

end
