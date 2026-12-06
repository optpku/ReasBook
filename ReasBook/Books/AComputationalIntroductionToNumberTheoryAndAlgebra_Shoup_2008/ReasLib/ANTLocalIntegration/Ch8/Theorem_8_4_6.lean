/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# Theorem 8.4.6: variance identities

The source (labelled `Theorem 8.18` inside §8.4, "Expectation and variance") states: let `X` be a
real-valued random variable with mean `μ := E[X]`, and let `a` and `b` be real numbers. Then

(i) `Var[X] = E[X²] - μ²`,
(ii) `Var[aX] = a² Var[X]`, and
(iii) `Var[X + b] = Var[X]`.

The source's finite sample-space sum `E[X] = Σ_ω X(ω) P(ω)` is recovered as the discrete
instance of
the general measure-theoretic surface used throughout §8.4: `E[·]` is the Bochner integral `μ[X]`
against the probability measure `μ`, and `Var[X]` is `ProbabilityTheory.variance X μ` (Definition
8.4.2). Mathlib already owns all three identities as `variance_eq_sub`, `variance_const_mul`, and
`variance_add_const`, so each clause below is a source-faithful bridge to its canonical owner,
recording the source's own finiteness/measurability side condition. A naming caveat is important:
in mathlib the second argument of `Var[X; μ]` is the probability *measure* `μ`, whereas the
source's
`μ := E[X]` is the *mean*, which is `μ[X]` in Lean. The canonical owners are recorded in the reuse
block at the end of the file.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem 8.4.6 (1) (source "Theorem 8.18"). For a real-valued random variable `X` whose second
moment is finite (`MemLp X 2 μ`, so that `E[X²]` and `E[X]²` are finite),
`Var[X] = E[X²] - E[X]²`,
i.e. `Var[X; μ] = μ[X ^ 2] - μ[X] ^ 2`. Beware of naming: the source writes the mean as `μ`, but
here `μ` is the probability measure and the mean is `μ[X]`. This is the canonical owner
`ProbabilityTheory.variance_eq_sub`; the finiteness hypothesis restores the source's own side
condition for this clause. -/
theorem variance_eq_expectation_sq_sub_sq {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ] = μ[X ^ 2] - μ[X] ^ 2 := by
      exact ProbabilityTheory.variance_eq_sub hX

/-- Theorem 8.4.6 (2) (source "Theorem 8.18"). For a real-valued random variable `X` and a real
number `a`, `Var[aX] = a² Var[X]`, i.e. `Var[fun ω ↦ a * X ω; μ] = a ^ 2 * Var[X; μ]`, where
`aX`
is the pointwise product `fun ω ↦ a * X ω`. This is the canonical owner
`ProbabilityTheory.variance_const_mul` and requires no side condition. -/
theorem variance_const_mul_eq_sq_mul (a : ℝ) (X : Ω → ℝ) :
    Var[fun ω ↦ a * X ω; μ] = a ^ 2 * Var[X; μ] := by
      apply ProbabilityTheory.variance_const_mul

/-- Theorem 8.4.6 (3) (source "Theorem 8.18"). For a real-valued random variable `X` that is
a.e. strongly measurable and a real number `b`, translation does not change the variance,
`Var[X + b] = Var[X]`, i.e. `Var[fun ω ↦ X ω + b; μ] = Var[X; μ]`. This is the canonical owner
`ProbabilityTheory.variance_add_const`; the measurability hypothesis is the source's own regularity
condition. -/
theorem variance_add_const_eq {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (b : ℝ) :
    Var[fun ω ↦ X ω + b; μ] = Var[X; μ] := by
      apply ProbabilityTheory.variance_add_const <;> exact hX

end

/-
Canonical reuse block: mathlib owners of the three variance identities. `variance_eq_sub` is the
exact owner of clause (1) with its `MemLp X 2 μ` finiteness hypothesis; `variance_const_mul` is the
exact owner of clause (2) in pointwise-multiplication form and is unconditional;
`variance_add_const` is the exact owner of clause (3). `variance_smul`, `variance_mul_const`, and
`variance_const_add` are
the companion scalar-action, right-multiplication, and left-translation generalizations recorded for
downstream use.
-/
#check @ProbabilityTheory.variance_eq_sub
#check @ProbabilityTheory.variance_const_mul
#check @ProbabilityTheory.variance_add_const
#check @ProbabilityTheory.variance_smul
#check @ProbabilityTheory.variance_mul_const
#check @ProbabilityTheory.variance_const_add
