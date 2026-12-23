/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1

open Filter Convex

section Theorem254

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ}

/-- Helper for Chapter02 Theorem 2.5.4: a gradient-vector witness at the ray point `x + t • d`
differentiate the scalar line-search objective without introducing the heavier `deriv` transport
layer. -/
theorem HasGradientVectorAt.hasDerivAt_lineSearchObjective
    {x d g0 : E} {t : ℝ}
    (hGrad : HasGradientVectorAt f g0 (x + t • d)) :
    HasDerivAt (LineSearch.profile f x d) (inner ℝ g0 d) t := by
  -- Differentiate the affine search ray and compose it with the recorded Fréchet derivative.
  change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • d) (inner ℝ g0 d) t
  have hRay : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  simpa [InnerProductSpace.toDualMap_apply_apply] using
    hGrad.hasFDerivAt.comp_hasDerivAt t hRay

end Theorem254
