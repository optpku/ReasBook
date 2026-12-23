/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.FDeriv.Inverse
import ReasLib.Optimization.Algorithms.Newton.Convergence

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Lemma_3_6_1.lean
Chapter 3.6, Lemma 3.6.1 (1). If `F` is `C¹` at `xStar` and its derivative there is
invertible, then nearby derivatives remain invertible and their inverses are uniformly
bounded in operator norm. The results use Mathlib's smoothness of operator inversion
at invertible maps (`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`).
-/
#check (@_root_.ContDiffAt.exists_isInvertible_fderiv_and_norm_inverse_le :
  ∀ {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (F : E → E) (xStar : E),
    ContDiffAt 𝕜 1 F xStar → (fderiv 𝕜 F xStar).IsInvertible →
      ∃ δ > 0, ∃ ξ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ →
        (fderiv 𝕜 F y).IsInvertible ∧ ‖(fderiv 𝕜 F y).inverse‖ ≤ ξ)

/- Chapter 3.6, Lemma 3.6.1 (2). Under the same hypotheses, the inverse derivative map
`y ↦ (fderiv 𝕜 F y).inverse` is continuous at `xStar`. -/
#check (@_root_.ContDiffAt.continuousAt_inverse_fderiv :
  ∀ {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (F : E → E) (xStar : E),
    ContDiffAt 𝕜 1 F xStar → (fderiv 𝕜 F xStar).IsInvertible →
      ContinuousAt (fun y : E ↦ (fderiv 𝕜 F y).inverse) xStar)

#check (@_root_.ContDiffAt.exists_isInvertible_fderiv_ball :
  ∀ {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (F : E → E) (xStar : E),
    ContDiffAt 𝕜 1 F xStar → (fderiv 𝕜 F xStar).IsInvertible →
      ∃ δ > 0, ∀ ⦃y : E⦄, ‖y - xStar‖ < δ → (fderiv 𝕜 F y).IsInvertible)
