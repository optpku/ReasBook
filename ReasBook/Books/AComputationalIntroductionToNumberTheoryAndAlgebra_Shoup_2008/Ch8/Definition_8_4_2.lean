/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# Definition 8.4.2: variance of a real-valued random variable

For a real-valued random variable `X` with mean `μ := E[X]`, the variance is
`Var[X] := E[(X - μ)²]`. It measures the spread or dispersion of the distribution of `X` around its
expected value, and since `(X - μ)²` is non-negative, `Var[X]` is always non-negative.

Mathlib already owns this notion exactly, so this item is pure canonical reuse. The mean `μ` is the
Bochner integral expectation `μ[X]`, and `Var[X]` is `ProbabilityTheory.variance X μ`, whose
definition `(evariance X μ).toReal` unfolds through `evariance X μ = ∫⁻ ω, ‖X ω - μ[X]‖ₑ ^ 2 ∂μ`,
i.e. `E[(X - μ[X])²]`. The non-negativity clause is the existing `variance_nonneg`, and the further
public facts — the computational form `E[X²] - μ²`, scaling `Var[aX] = a² Var[X]`, translation
invariance `Var[X + b] = Var[X]`, and dependence only on the distribution as captured by a.e.
equality — are existing companion theorems. The labeled main entry is therefore the canonical
`#check` block below; no new declaration, instance, or sibling foundation module is warranted.
-/

open MeasureTheory
open scoped ProbabilityTheory

/-
Definition 8.4.2. Mathlib's canonical owner is `ProbabilityTheory.variance X μ`, defined as
`(evariance X μ).toReal` where `evariance X μ = ∫⁻ ω, ‖X ω - μ[X]‖ₑ ^ 2 ∂μ`. Here `μ[X]` is the
expectation `E[X]`, so `variance X μ` is exactly `E[(X - μ)²]`; the source's finite sample-space
presentation is a special case of the general measure `μ : Measure Ω`. Non-negativity is
`variance_nonneg`, the identity `Var[X] = E[X²] - μ²` is `variance_eq_sub` (under
`IsProbabilityMeasure μ` and `MemLp X 2 μ`), `variance_const_mul`/`variance_smul` give
`Var[aX] = a² Var[X]`, `variance_add_const` gives `Var[X + b] = Var[X]`, and `variance_congr`
transports the value along `X =ᵐ[μ] Y` (the sense in which variance depends only on the distribution
of `X`).
-/
#check @ProbabilityTheory.variance
#check @ProbabilityTheory.evariance
#check @ProbabilityTheory.variance_nonneg
#check @ProbabilityTheory.variance_eq_sub
#check @ProbabilityTheory.variance_const_mul
#check @ProbabilityTheory.variance_add_const
#check @ProbabilityTheory.variance_congr
