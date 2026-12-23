/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.Extr

-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u}

/- Text 6.1.1 transfers the accuracy of a smoothed surrogate to the original objective.
The surrogate minimizer is expressed by `IsMinOn fμ Set.univ xμStar`. The lower and upper
approximation inequalities, together with surrogate suboptimality at `x`, bound the objective
gap `f x - f xStar` for any comparison point. When `xStar` is an exact minimizer of `f`,
this is the defining inequality of the Chapter 3 predicate `IsApproximateSolution f xStar ε x`.

The scale choice `cμ * ε ≤ μ`, the Lipschitz bound `Lμ ≤ CL / μ`, and the input
oracle estimate give an explicit inverse-accuracy bound via the shared scalar theorem
`Real.natCast_le_inv_scale_of_sqrt_bound`.
-/

-- Proof sketch: compare the original objective and the smoothed surrogate at `x` and at a
-- comparison point `xStar`. The lower approximation bound gives
-- `f x ≤ fμ x + ε / 2`, the surrogate suboptimality gives
-- `fμ x ≤ fμ xμStar + ε / 2`, the minimizer property of `xμStar` and the upper approximation bound
-- give `fμ xμStar ≤ fμ xStar ≤ f xStar`, and rearranging yields the raw objective-gap estimate
-- `f x - f xStar ≤ ε`.
/-- If the smoothed surrogate approximates the original objective within `ε / 2` from below and
never exceeds it, then an `ε / 2`-accurate point for the surrogate relative to an exact smoothed
minimizer has original objective value at most `ε` above any chosen comparison point `xStar`. -/
theorem sub_le_epsilon_of_smoothedObjective_suboptimality
    {f fμ : E → ℝ} {x xStar xμStar : E} {ε : ℝ}
    (hxμStar : IsMinOn fμ Set.univ xμStar)
    (happrox_lower : ∀ z : E, f z ≤ fμ z + ε / 2)
    (happrox_upper : ∀ z : E, fμ z ≤ f z)
    (hstructured_step : fμ x ≤ fμ xμStar + ε / 2) :
    f x - f xStar ≤ ε := by
  have hxμStar_le : fμ xμStar ≤ fμ xStar := (isMinOn_univ_iff.mp hxμStar) xStar
  linarith [happrox_lower x, hstructured_step, hxμStar_le, happrox_upper xStar]

/-- If `xStar` is an exact minimizer of `f`, the transferred objective-gap inequality
`f x - f xStar ≤ ε` states that `x` is an `ε`-approximate solution relative to `xStar`. -/
theorem isApproximateSolution_of_smoothedObjective_suboptimality
    {f fμ : E → ℝ} {x xStar xμStar : E} {ε : ℝ}
    (hxStar : IsMinOn f Set.univ xStar)
    (hxμStar : IsMinOn fμ Set.univ xμStar)
    (happrox_lower : ∀ z : E, f z ≤ fμ z + ε / 2)
    (happrox_upper : ∀ z : E, fμ z ≤ f z)
    (hstructured_step : fμ x ≤ fμ xμStar + ε / 2) :
    f x - f xStar ≤ ε :=
  sub_le_epsilon_of_smoothedObjective_suboptimality hxμStar happrox_lower happrox_upper hstructured_step

-- Proof sketch: the approximation assumptions transfer `ε / 2` surrogate accuracy to the Chapter
-- 6 raw objective-gap estimate by `sub_le_epsilon_of_smoothedObjective_suboptimality`. For
-- the oracle bound, rewrite `Lμ / (ε / 2)` as `(2 * Lμ) / ε` and apply the shared scalar
-- theorem with Lipschitz bound `2 * Lμ ≤ (2 * CL) / μ`.
/-- Text 6.1.1-Structure Helps Beyond Black-Box: once an objective admits a structured smoothing
scheme whose surrogate `f_μ` lies between `f - ε / 2` and `f`, whose gradient Lipschitz constant
satisfies `L_μ ≤ C_L / μ`, and whose smoothing parameter is chosen on the scale `μ ≳ ε`, any
fast-gradient method that solves the surrogate to accuracy `ε / 2` produces a point whose
original objective value is at most `ε` above any chosen comparison point `xStar`, with oracle
complexity bounded by a constant multiple of `ε⁻¹`. -/
theorem structured_smoothing_yields_suboptimality_with_inv_epsilon_oracle_bound
    {f fμ : E → ℝ} {x xStar xμStar : E}
    {ε μ Lμ CL CF cμ : ℝ} {N : ℕ}
    (hε : 0 < ε)
    (hcμ : 0 < cμ)
    (hCF : 0 ≤ CF)
    (hxμStar : IsMinOn fμ Set.univ xμStar)
    (happrox_lower : ∀ z : E, f z ≤ fμ z + ε / 2)
    (happrox_upper : ∀ z : E, fμ z ≤ f z)
    (hμ : cμ * ε ≤ μ)
    (hLμ : Lμ ≤ CL / μ)
    (hstructured_step : fμ x ≤ fμ xμStar + ε / 2)
    (horacle : (N : ℝ) ≤ CF * Real.sqrt (Lμ / (ε / 2))) :
    f x - f xStar ≤ ε ∧
      (N : ℝ) ≤ (CF * Real.sqrt (2 * CL / cμ)) / ε := by
  refine ⟨?_, ?_⟩
  · exact
      sub_le_epsilon_of_smoothedObjective_suboptimality hxμStar
        happrox_lower happrox_upper hstructured_step
  · have horacle' : (N : ℝ) ≤ CF * Real.sqrt ((2 * Lμ) / ε) := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      have hrewrite : Lμ / (ε / 2) = (2 * Lμ) / ε := by
        field_simp [hε_ne]
      simpa only [hrewrite] using horacle
    have hLμ' : 2 * Lμ ≤ (2 * CL) / μ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hLμ (by positivity)
    exact Real.natCast_le_inv_scale_of_sqrt_bound hε hcμ hCF hμ hLμ' horacle'

/-- Text 6.1.1-Structure Helps Beyond Black-Box: if `xStar` is an exact minimizer of `f`,
structured smoothing turns the surrogate `ε / 2`-accuracy guarantee into the defining
`ε`-approximate objective-gap inequality `f x - f xStar ≤ ε`, with oracle complexity
bounded by a constant multiple of `ε⁻¹`. -/
theorem approx_solution_and_oracle_bound_of_smoothing
    {f fμ : E → ℝ} {x xStar xμStar : E}
    {ε μ Lμ CL CF cμ : ℝ} {N : ℕ}
    (hxStar : IsMinOn f Set.univ xStar)
    (hε : 0 < ε)
    (hcμ : 0 < cμ)
    (hCF : 0 ≤ CF)
    (hxμStar : IsMinOn fμ Set.univ xμStar)
    (happrox_lower : ∀ z : E, f z ≤ fμ z + ε / 2)
    (happrox_upper : ∀ z : E, fμ z ≤ f z)
    (hμ : cμ * ε ≤ μ)
    (hLμ : Lμ ≤ CL / μ)
    (hstructured_step : fμ x ≤ fμ xμStar + ε / 2)
    (horacle : (N : ℝ) ≤ CF * Real.sqrt (Lμ / (ε / 2))) :
    f x - f xStar ≤ ε ∧
      (N : ℝ) ≤ (CF * Real.sqrt (2 * CL / cμ)) / ε :=
  structured_smoothing_yields_suboptimality_with_inv_epsilon_oracle_bound
    hε hcμ hCF hxμStar happrox_lower happrox_upper hμ hLμ hstructured_step horacle

end
