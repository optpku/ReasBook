/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}

namespace ConjugateGradientRun

/-- The derivative of the canonical line-search profile at `0` is the current directional
derivative `⟪g_k, d_k⟫_ℝ`. -/
theorem deriv_lineSearchObjective_zero (method : ConjugateGradientRun E f) (k : ℕ) :
    deriv (LineSearch.profile f (method.x k) (method.d k)) 0 =
      inner ℝ (method.g k) (method.d k) := by
  simpa [zero_smul, add_zero, (method.hasGradientAt k).gradient] using
    deriv_lineSearchObjective_apply f (method.x k) (method.d k) 0
      (by simpa using (method.hasGradientAt k).differentiableAt)

/-- If the accepted step realizes the next recorded iterate, the derivative of the canonical
line-search profile at `α k` is the next directional derivative `⟪g_(k+1), d_k⟫_ℝ`. -/
theorem deriv_lineSearchObjective_step
    (method : ConjugateGradientRun E f) (k : ℕ)
    (hUpdate : method.x (k + 1) = method.x k + method.α k • method.d k) :
    deriv (LineSearch.profile f (method.x k) (method.d k)) (method.α k) =
      inner ℝ (method.g (k + 1)) (method.d k) := by
  have hGrad :
      HasGradientAt f (method.g (k + 1)) (method.x k + method.α k • method.d k) := by
    simpa [hUpdate] using method.hasGradientAt (k + 1)
  simpa using hGrad.deriv_lineSearchObjective_apply

/-- A nonlinear conjugate-gradient run satisfies the Wolfe-Powell rule with parameters `ρ` and
`σ` when each nonstationary step follows the recorded iterate update and satisfies the Chapter 2
weak-Wolfe condition on the canonical line-search profile `LineSearch.profile f (x_k) d_k`.
This is the reusable run-level Wolfe bridge for Chapter 4 methods. -/
structure WolfePowell (f : E → ℝ) (method : ConjugateGradientRun E f) where
  ρ : ℝ
  σ : ℝ
  wolfeParameters : WolfePowellParameters ρ σ
  update (k : ℕ) :
    method.g k ≠ 0 →
      method.x (k + 1) = method.x k + method.α k • method.d k
  wolfe (k : ℕ) :
    method.g k ≠ 0 →
      WolfePowellCondition
        (LineSearch.profile f (method.x k) (method.d k))
        (deriv (LineSearch.profile f (method.x k) (method.d k)))
        ρ σ (method.α k)

namespace WolfePowell

variable {method : ConjugateGradientRun E f}

/-- A Wolfe-Powell run carries the admissible Wolfe-Powell parameter inequalities. -/
instance (hWolfe : WolfePowell f method) : WolfePowellParameters hWolfe.ρ hWolfe.σ :=
  hWolfe.wolfeParameters

/-- Any nonstationary accepted Wolfe-Powell step is positive. -/
theorem alpha_pos
    (hWolfe : WolfePowell f method) (k : ℕ) (hk : method.g k ≠ 0) :
    0 < method.α k :=
  (hWolfe.wolfe k hk).step_pos

/-- Any nonstationary accepted Wolfe-Powell step satisfies the Armijo inequality on the recorded
search ray. -/
theorem armijo
    (hWolfe : WolfePowell f method) (k : ℕ) (hk : method.g k ≠ 0) :
    f (method.x k + method.α k • method.d k) ≤
      f (method.x k) + hWolfe.ρ * method.α k * inner ℝ (method.g k) (method.d k) := by
  let _ := hk
  simpa [LineSearch.profile_apply, LineSearch.profile_zero,
    method.deriv_lineSearchObjective_zero k] using
    (hWolfe.wolfe k hk).sufficientDecrease

/-- Any nonstationary accepted Wolfe-Powell step satisfies the curvature inequality in the
run-level directional-derivative form used in Chapter 4. -/
theorem curvature
    (hWolfe : WolfePowell f method) (k : ℕ) (hk : method.g k ≠ 0) :
    hWolfe.σ * inner ℝ (method.g k) (method.d k) ≤
      inner ℝ (method.g (k + 1)) (method.d k) := by
  let _ := hk
  simpa [method.deriv_lineSearchObjective_zero k,
    method.deriv_lineSearchObjective_step k (hWolfe.update k hk)] using
    (hWolfe.wolfe k hk).curvature

end WolfePowell

/-- A nonlinear conjugate-gradient run satisfies the strong Wolfe-Powell rule with parameters
`ρ` and `σ` when each nonstationary step follows the recorded iterate update and satisfies the
Chapter 2 strong-Wolfe condition on the canonical line-search profile
`LineSearch.profile f (x_k) d_k`, together with the sharper restriction `σ < 1 / 2` used in
Chapter 4.3. This keeps the source-facing strong-Wolfe rule separate from the weaker
Wolfe-Powell curvature inequality. -/
structure StrongWolfePowell (f : E → ℝ) (method : ConjugateGradientRun E f) where
  ρ : ℝ
  σ : ℝ
  wolfeParameters : WolfePowellParameters ρ σ
  update (k : ℕ) :
    method.g k ≠ 0 →
      method.x (k + 1) = method.x k + method.α k • method.d k
  sigma_lt_half : σ < 1 / 2
  strongWolfe (k : ℕ) :
    method.g k ≠ 0 →
      StrongWolfeCondition
        (LineSearch.profile f (method.x k) (method.d k))
        (deriv (LineSearch.profile f (method.x k) (method.d k)))
        ρ σ (method.α k)

namespace StrongWolfePowell

variable {method : ConjugateGradientRun E f}

/-- A strong-Wolfe-Powell run carries the admissible Wolfe-Powell parameter inequalities. -/
instance (hWolfe : StrongWolfePowell f method) : WolfePowellParameters hWolfe.ρ hWolfe.σ :=
  hWolfe.wolfeParameters

/-- Any nonstationary accepted strong-Wolfe-Powell step is positive. -/
theorem alpha_pos
    (hWolfe : StrongWolfePowell f method) (k : ℕ) (hk : method.g k ≠ 0) :
    0 < method.α k :=
  (hWolfe.strongWolfe k hk).step_pos

/-- Any nonstationary accepted strong-Wolfe-Powell step satisfies the Armijo inequality on the
recorded search ray. -/
theorem armijo
    (hWolfe : StrongWolfePowell f method) (k : ℕ) (hk : method.g k ≠ 0) :
    f (method.x k + method.α k • method.d k) ≤
      f (method.x k) + hWolfe.ρ * method.α k * inner ℝ (method.g k) (method.d k) := by
  let _ := hk
  simpa [LineSearch.profile_apply, LineSearch.profile_zero,
    method.deriv_lineSearchObjective_zero k] using
    (hWolfe.strongWolfe k hk).sufficientDecrease

/-- Any nonstationary accepted strong-Wolfe-Powell step satisfies the strong curvature
inequality in the run-level directional-derivative form used in Chapter 4. -/
theorem strongCurvature
    (hWolfe : StrongWolfePowell f method) (k : ℕ)
    (hk : method.g k ≠ 0) :
    |inner ℝ (method.g (k + 1)) (method.d k)| ≤
      -hWolfe.σ * inner ℝ (method.g k) (method.d k) := by
  let _ := hk
  simpa [method.deriv_lineSearchObjective_zero k,
    method.deriv_lineSearchObjective_step k (hWolfe.update k hk)] using
    (hWolfe.strongWolfe k hk).strongCurvature

end StrongWolfePowell

end ConjugateGradientRun

end
