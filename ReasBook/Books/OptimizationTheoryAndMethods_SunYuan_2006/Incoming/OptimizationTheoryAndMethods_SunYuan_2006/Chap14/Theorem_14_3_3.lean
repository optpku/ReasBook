/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_3
import Mathlib.Tactic.Recall

noncomputable section
section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
open Filter
namespace SubgradientMethod

-- S-116-L75
recall _root_.SubgradientMethod.exists_pos_stepsize_liminf_le_optimalValue_add [FiniteDimensional ℝ E]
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
            f⋆[f] + δ

end SubgradientMethod
end
end
