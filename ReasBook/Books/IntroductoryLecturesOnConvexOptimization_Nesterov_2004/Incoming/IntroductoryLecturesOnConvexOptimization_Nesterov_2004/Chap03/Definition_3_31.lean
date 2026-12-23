/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Duality.WeightedPrimalDualGap

open scoped BigOperators

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_31.lean
Definition 3.31: the gap function certificate attached to test points `y_k`, scaling
coefficients `α_k`, and a map `g` is the function
`δ_N(x) = ∑_{k=0}^N α_k ⟪g(y_k), y_k - x⟫`. -/
#check (_root_.ReasLib.Optimization.Duality.gapFunctionCertificate :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {N : ℕ} (_y : Fin (N + 1) → E) (_α : Fin (N + 1) → ℝ) (_g : E → E),
      E → ℝ)

/- Evaluating the gap function certificate expands to its defining weighted inner-product sum. -/
#check (_root_.ReasLib.Optimization.Duality.gapFunctionCertificate_apply :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {N : ℕ} (y : Fin (N + 1) → E) (α : Fin (N + 1) → ℝ) (g : E → E) (x : E),
      _root_.ReasLib.Optimization.Duality.gapFunctionCertificate y α g x =
        ∑ k, α k * inner ℝ (g (y k)) (y k - x))
