/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_3
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Proposition 5.3.1 (well-definedness of the Abel integral)

Source (Shoup, §5.3). For the concrete partial-sum step function
`C(t) := abelStepFunction c k t = ∑ i ∈ Finset.Icc k ⌊t⌋₊, c i` and a function with continuous
derivative `f'` on the interval `[k, x]` (`x ≥ k`), the integrand `C(t) * f'(t)` is piecewise
continuous on `[k, x]`, so the Abel integral `∫_k^x C(t) f'(t) dt` is well defined.

(Reference `{A4}` of the source's appendix is not part of the uploaded bundle, so this item is
stated at the level of local integrability: the standard measure-theoretic meaning of "the
integral is well defined" on a set, together with the interval-integrability form used by
`∫ t in k..x, ...`.)
-/

@[expose] public section

/-- Proposition 5.3.1: for `x ≥ k` and `f'` continuous on `[k, x]`, the integrand `C(t) f'(t)`,
where `C = abelStepFunction c k` is the partial-sum step function
`C(t) = ∑ i ∈ Finset.Icc k ⌊t⌋₊, c i`, is locally integrable on `[k, x]`; hence the Abel integral
`∫_k^x C(t) f'(t) dt` is well defined. -/
theorem abelIntegrand_locallyIntegrableOn (c : ℕ → ℝ) (k : ℕ) (x : ℝ) (f' : ℝ → ℝ)
    (hx : (k : ℝ) ≤ x) (hf' : ContinuousOn f' (Set.Icc (k : ℝ) x)) :
    MeasureTheory.LocallyIntegrableOn
      (fun t ↦ abelStepFunction c k t * f' t) (Set.Icc (k : ℝ) x) :=
  sorry

/-- Companion for Proposition 5.3.1: under the same hypotheses, the integrand
`t ↦ abelStepFunction c k t * f' t` is interval integrable on `[k, x]`, so the source integral
`∫ t in k..x, C(t) f'(t) dt` is well defined. -/
theorem abelIntegrand_intervalIntegrable (c : ℕ → ℝ) (k : ℕ) (x : ℝ) (f' : ℝ → ℝ)
    (hx : (k : ℝ) ≤ x) (hf' : ContinuousOn f' (Set.Icc (k : ℝ) x)) :
    IntervalIntegrable
      (fun t ↦ abelStepFunction c k t * f' t) MeasureTheory.volume (k : ℝ) x :=
  sorry
