/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_4.SecantSlopeMeanValueCore

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}
variable {g : E → E}

/-- Helper for Chapter02 Theorem 2.5.4: once the mean-value point is known, the raywise gradient
bound turns its inner-product remainder into the final secant error estimate. -/
lemma shortRayInnerPairingAbs_le_gradDiffNorm
    {x u : E}
    {β C ξ : ℝ}
    (hgrad_bound :
      ∀ s ∈ Set.Icc (0 : ℝ) β, ‖g (x + s • u) - g x‖ ≤ C)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) β) :
    |inner ℝ (g (x + ξ • u) - g x) u| ≤ C * ‖u‖ := by
  -- Bound the inner product by the product of norms, then plug in the short-ray hypothesis.
  exact
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (hgrad_bound ξ hξ) (norm_nonneg u))

/-- Helper for Chapter02 Theorem 2.5.4: if the gradient variation along a short ray is bounded
by `C`, then the normalized secant slope differs from the base directional derivative by at most
`C * ‖u‖`. -/
lemma shortRaySecantSlopeError_le_gradDiffNorm
    (x0 : E)
    (h_hasGradient :
      ∀ y ∈ initialSublevelSet f x0, HasGradientVectorAt f (g y) y)
    {x u : E}
    {β C : ℝ}
    (hβ : 0 < β)
    (hsegment :
      ∀ s ∈ Set.Icc (0 : ℝ) β, x + s • u ∈ initialSublevelSet f x0)
    (hgrad_bound :
      ∀ s ∈ Set.Icc (0 : ℝ) β, ‖g (x + s • u) - g x‖ ≤ C) :
    |((f (x + β • u) - f x) / β) - inner ℝ (g x) u| ≤ C * ‖u‖ := by
  -- Route correction: reuse the canonical interior witness from `SecantSlopeMeanValueCore`
  -- instead of rebuilding the centered-profile derivative ladder in this file.
  obtain ⟨ξ, hξ, hsec⟩ :=
    shortRayCenteredSecant_eq_innerAtInterior
      (f := f) (g := g) x0 h_hasGradient hβ hsegment
  have hξIcc : ξ ∈ Set.Icc (0 : ℝ) β := ⟨hξ.1.le, hξ.2.le⟩
  -- Rewrite the secant error at the mean-value point and apply the pointwise gradient bound there.
  calc
    |((f (x + β • u) - f x) / β) - inner ℝ (g x) u| =
        |inner ℝ (g (x + ξ • u) - g x) u| := by
          rw [hsec]
    _ ≤ C * ‖u‖ :=
      shortRayInnerPairingAbs_le_gradDiffNorm
        (g := g) hgrad_bound hξIcc

end Theorem254
