/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_3.ConstantStepLiminf

noncomputable section

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

open Filter

namespace SubgradientMethod

/-- Chapter14 Theorem 14.3.3: in a finite-dimensional real inner-product space, let `f` be
convex and assume `S⋆[f]` is nonempty. Then for every `δ > 0` there exists `r > 0` such that
every Algorithm 14.3.1 execution `method` for `f` with constant stepsize `α ∈ (0, r)` satisfies
`liminf_(k → ∞) f(x_k) ≤ f⋆[f] + δ`. The positivity side condition on `α` is encoded through
`method.HasConstantStepSize α`, since Algorithm 14.3.1 records only positive stepsizes. -/
theorem exists_pos_stepsize_liminf_le_optimalValue_add
    [FiniteDimensional ℝ E]
    (f : E → ℝ)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_solution : Set.Nonempty (S⋆[f]))
    {δ : ℝ} (hδ : 0 < δ)
    :
    ∃ r : ℝ, 0 < r ∧
      ∀ (method : SubgradientMethod E), method.objective = f →
        ∀ ⦃α : ℝ⦄, α < r →
          method.HasConstantStepSize α →
          Filter.liminf (fun k : ℕ ↦ f (method (k + 1))) Filter.atTop ≤
            f⋆[f] + δ := by
  -- Route correction: replace the false global shell-constants route by a local `δ / 2`
  -- sublevel ball around one minimizer and the resulting fixed bad-step distance drop.
  rcases h_solution with ⟨xStar, hxStar⟩
  have h_solution_nonempty : Set.Nonempty (S⋆[f]) := ⟨xStar, hxStar⟩
  rcases exists_sublevelBall_le_optimalValue_add_halfDelta f h_convex hxStar hδ with
    ⟨ρ, hρ_pos, hball⟩
  refine ⟨2 * ρ, by positivity, ?_⟩
  · intro method hobjective α hα_lt hα
    have hFreq :
        ∃ᶠ k : ℕ in atTop, f (method (k + 1)) ≤ f⋆[f] + δ :=
      frequently_objective_le_optimalValue_add_of_badBall
        f hxStar hρ_pos hδ hball hobjective hα_lt hα
    exact liminf_le_optimalValue_add_of_frequently_objective_le f h_solution_nonempty hFreq

#print axioms SubgradientMethod.exists_pos_stepsize_liminf_le_optimalValue_add

end SubgradientMethod

end
