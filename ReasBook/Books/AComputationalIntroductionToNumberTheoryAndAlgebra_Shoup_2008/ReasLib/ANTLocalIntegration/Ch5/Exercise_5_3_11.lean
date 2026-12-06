/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exercise 5.3.11 (Euler's summation formula)

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 132.



  ∑_{i = a}^{b} f(i) - ∫_a^b f(t) dt = f(a) + ∫_a^b (t - ⌊t⌋) f'(t) dt.

The bare sum `∑_{i = a}^{b} f(i)` over the integers `i ∈ [a, b]` is stated as the finite sum
`∑ i ∈ Finset.Icc a b, f (i : ℝ)`, and the integral `∫_a^b` as the interval integral
`∫ t in (a : ℝ)..(b : ℝ)`. The correction factor `t - ⌊t⌋` is `Int.fract t`; the source's
"continuous derivative on `[a, b]`" is split into the pointwise derivative `HasDerivAt f (f' t) t`
on `[a, b]` and the continuity of `f'` on `[a, b]`.

The source derivation goes through Abel's identity (`abel_identity`, Ch5/Theorem_5_3_3.lean) applied
to the sequence `cᵢ ≡ 1` for `i ≥ a`, so its partial-sum step function is `C(t) = ⌊t⌋ - a + 1`; the
canonical vocabulary reused here is `Int.fract` and the interval-integral calculus lemmas (e.g.
`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
-/

@[expose] public section

open MeasureTheory Finset intervalIntegral

/-- Exercise 5.3.11 (Euler's summation formula). If `f : ℝ → ℝ` has a continuous derivative
`f' : ℝ → ℝ` on the interval `[a, b]`, where `a ≤ b` are integers, then

  ∑_{i = a}^{b} f(i) - ∫_a^b f(t) dt = f(a) + ∫_a^b (t - ⌊t⌋) f'(t) dt.

This is the exact source equality, with the integer sum as `∑ i ∈ Finset.Icc a b, f (i : ℝ)` and the
integrals as interval integrals `∫ t in (a : ℝ)..(b : ℝ)`. -/
theorem euler_summation_formula (f f' : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc (a : ℝ) (b : ℝ))) :
    ∑ i ∈ Finset.Icc a b, f (i : ℝ) - ∫ t in (a : ℝ)..(b : ℝ), f t =
      f (a : ℝ) + ∫ t in (a : ℝ)..(b : ℝ), (t - ⌊t⌋) * f' t :=
  sorry
