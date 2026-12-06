/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Notation

/-!
# Theorem 8.4.2: expectation of a product of independent random variables

The source (labelled `Theorem 8.15` inside §8.4, "Expectation and variance") states: if `X` and `Y`
are independent real-valued random variables, then `E[XY] = E[X] · E[Y]`. It is preceded by the
remark that expectation is linear but not multiplicative in general, except for independent
variables. The source proves the identity by writing the expectation as the double sum
`Σ_{s,t} s t P[(X = s) ∩ (Y = t)]`, splitting the joint probability using independence, and
factoring the two single sums.

Mathlib already owns this result exactly as
`ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral` (pointwise form) and
`IndepFun.integral_mul_eq_mul_integral` (product form) over any `RCLike 𝕜`. In the general
measure-theoretic formulation, `X` and `Y` are real-valued functions `Ω → ℝ` on a probability space
`(Ω, μ)` — the source's finite probability distribution `P` — their independence is
`ProbabilityTheory.IndepFun X Y μ`, written with the scoped notation `X ⟂ᵢ[μ] Y`, and `E[·]` is the
Bochner integral `μ[X] = ∫ x, X x ∂μ`. The source's finite sample-space presentation and its
per-event independence condition are recovered as the atomic instance of this general surface
rather than copied literally.

The source states the identity without a separate finiteness hypothesis; the canonical theorem
uses only almost-everywhere strong measurability of `X` and `Y`. Product integrability under
independence and finite expectations is a separate downstream fact, exposed below as an unlabeled
companion check.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ}

/-
Theorem 8.4.2. If `X` and `Y` are independent real-valued random variables on a probability
space `(Ω, μ)`, then `E[XY] = E[X] · E[Y]`, that is
`∫ ω, X ω * Y ω ∂μ = μ[X] * μ[Y]`. The source's finite distribution `P` is read as a probability
measure `μ`, and `E[·]` as the Bochner integral against `μ` (notation `μ[·]`).
-/
#check (ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral (𝕜 := ℝ) (μ := μ) (X := X)
  (Y := Y) :
  X ⟂ᵢ[μ] Y → AEStronglyMeasurable X μ → AEStronglyMeasurable Y μ →
    ∫ ω, X ω * Y ω ∂μ = μ[X] * μ[Y])

-- Companion check: the same identity in the product notation `μ[X * Y] = μ[X] * μ[Y]`.
#check (ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral (𝕜 := ℝ) (μ := μ) (X := X)
  (Y := Y) :
  X ⟂ᵢ[μ] Y → AEStronglyMeasurable X μ → AEStronglyMeasurable Y μ →
    μ[X * Y] = μ[X] * μ[Y])

-- Companion check: independence and finite expectations make the product integrable.
#check (ProbabilityTheory.IndepFun.integrable_mul (Ω := Ω) (E := ℝ) (μ := μ) (X := X) (Y := Y) :
  X ⟂ᵢ[μ] Y → Integrable X μ → Integrable Y μ → Integrable (X * Y) μ)

-- Companion check: the bilinear generalization of the product-expectation identity.
#check (ProbabilityTheory.IndepFun.integral_bilin' (Ω := Ω) (E := ℝ) (F := ℝ) (G := ℝ) (μ := μ)
  (X := X) (Y := Y) :
  X ⟂ᵢ[μ] Y → AEStronglyMeasurable X μ → AEStronglyMeasurable Y μ →
    (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) → (c : NNReal) → c ≠ 0 →
    (∀ x y, c * ‖x‖ * ‖y‖ ≤ ‖B x y‖) →
    ∫ ω, B (X ω) (Y ω) ∂μ = B μ[X] μ[Y])
