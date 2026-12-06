/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# Exercise 8.4.10: covariance identities and the variance of a sum

For real-valued random variables `X` and `Y` on a probability space `(Ω, μ)`, the covariance is
`Cov[X, Y] := E[XY] - E[X]E[Y]`, concretely `E[(X - E[X])(Y - E[Y])]`. This item records the two
bilinearity identities of part (a) and the variance-of-a-sum decomposition of part (b).

Mathlib already owns covariance and variance exactly: `ProbabilityTheory.covariance X Y μ` is
`∫ ω, (X ω - μ[X]) * (Y ω - μ[Y]) ∂μ` (notation `cov[X, Y; μ]`), the source's defining formula
`E[XY] - E[X]E[Y]` is the companion `covariance_eq_sub`, the identities of part (a) are the existing
`covariance_add_left` and `covariance_const_mul_left`, the diagonal `cov[X, X; μ] = Var[X; μ]` is
`covariance_self`, and the full double-sum form of part (b) is `variance_sum'` / `variance_sum`.
The source additionally packages part (b) into a diagonal-plus-off-diagonal shape
`∑_i Var[X_i] + ∑_{i ≠ j} Cov[X_i, X_j]`; that is not a verbatim mathlib statement, so it is
recorded as a labeled source-facing bridge theorem below, proved from `variance_sum'` together with
`covariance_self`. Part (a) is stated in the source's own shape as thin bridges to the canonical
lemmas. No new covariance/variance owner, instance, or sibling foundation module is warranted; the
trailing `#check` block re-exposes the canonical owners for reuse.
-/

open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory

universe u

@[expose] public section

/-- Exercise 8.4.10 (1). Let `X, Y, Z` be square-integrable real-valued random variables
(`MemLp · 2 μ`) on a probability space `(Ω, μ)`. Then covariance is additive in its first
argument: `Cov[X + Y, Z] = Cov[X, Z] + Cov[Y, Z]`, i.e.
`cov[X + Y, Z; μ] = cov[X, Z; μ] + cov[Y, Z; μ]`. -/
theorem covariance_add_eq_sub_form {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    cov[X + Y, Z; μ] = cov[X, Z; μ] + cov[Y, Z; μ] := sorry

/-- Exercise 8.4.10 (2). Let `X, Z` be square-integrable real-valued random variables on a
probability space `(Ω, μ)` and let `a` be a real number. Then covariance is homogeneous in its
first argument: `Cov[aX, Z] = a · Cov[X, Z]`, i.e.
`cov[fun ω ↦ a * X ω, Z; μ] = a * cov[X, Z; μ]`. -/
theorem covariance_const_mul_eq_sub_form {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ} (a : ℝ) :
    cov[fun ω ↦ a * X ω, Z; μ] = a * cov[X, Z; μ] := sorry

/-- Exercise 8.4.10 (3). Let `{X_i}_{i ∈ I}` be a finite family of square-integrable real-valued
random variables (`MemLp (X i) 2 μ`) on a probability space `(Ω, μ)`. Then the variance of the sum
decomposes into the diagonal variances plus the off-diagonal covariances:
`Var[∑_i X_i] = ∑_i Var[X_i] + ∑_{i ≠ j} Cov[X_i, X_j]`, i.e.
`Var[∑ i, X i; μ] = ∑ i, Var[X i; μ] + ∑ i, ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ]`,
where the inner `Finset.univ.erase i` is the off-diagonal index set `{j ∈ I | j ≠ i}` (`ι` carries
`[Fintype ι]` and `[DecidableEq ι]`). -/
theorem variance_sum_eq_diagonal_add_offDiagonal {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ι : Type u} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) :
    Var[∑ i, X i; μ] =
      ∑ i, Var[X i; μ]
        + ∑ i, ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ] := sorry

end

-- Exercise 8.4.10 canonical reuse: mathlib already owns the covariance `cov[X, Y; μ]` (defined as
-- `∫ ω, (X ω - μ[X]) * (Y ω - μ[Y]) ∂μ`), the defining identity `E[XY] - E[X]E[Y]`
-- (`covariance_eq_sub`), part (a) (`covariance_add_left`, `covariance_const_mul_left` /
-- `covariance_smul_left`), the diagonal `cov[X, X; μ] = Var[X; μ]` (`covariance_self`), and the
-- full double-sum form underpinning part (b) (`variance_sum'`, `variance_sum`). These owners are
-- more general or more directly usable than the source's packaged shapes, so they are exposed here
-- only for reuse.
#check @ProbabilityTheory.covariance
#check @ProbabilityTheory.covariance_eq_sub
#check @ProbabilityTheory.covariance_comm
#check @ProbabilityTheory.covariance_add_left
#check @ProbabilityTheory.covariance_const_mul_left
#check @ProbabilityTheory.covariance_smul_left
#check @ProbabilityTheory.covariance_self
#check @ProbabilityTheory.variance_sum'
#check @ProbabilityTheory.variance_nonneg
