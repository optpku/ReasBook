/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounding an expectation by a constant multiple

On a finite measure space `(Ω, μ)`, if the real-valued functions `X` and `Y` are almost everywhere
non-negative and `Y ≤ c` almost everywhere for a constant `c : ℝ`, then the expectation of the
product is at most `c` times the expectation of `X`, provided `X` and `ω ↦ X ω * Y ω` are
integrable. No sign condition on `c` is needed: non-negativity of `X` and the bound on `Y` already
give the pointwise domination `X · Y ≤ c · X`.
-/

universe u

open MeasureTheory

namespace MeasureTheory

public section

/-- If `X` and `Y` are almost everywhere non-negative on a finite measure space and `Y ≤ c` almost
everywhere, then `∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, X ω ∂μ`, assuming `X` and `X * Y` are
integrable. -/
theorem integral_mul_le_const_mul_integral_of_ae_le {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : Ω → ℝ} {c : ℝ} (hX : 0 ≤ᵐ[μ] X)
    (hY : 0 ≤ᵐ[μ] Y) (hYc : Y ≤ᵐ[μ] fun _ ↦ c) (hXint : Integrable X μ)
    (hXYint : Integrable (fun ω ↦ X ω * Y ω) μ) :
    ∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, X ω ∂μ := sorry

end

end MeasureTheory
