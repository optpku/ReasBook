/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Proposition_7_14

import ReasLib.Analysis.Convex.AbsLinearLogSumExp.Smoothness

open scoped Gradient PositiveDefMatrixNorm SmoothConvex

/- Proposition 7.15 lies in the Chapter 7 smoothing / weighted-seminorm smoothness domain.

Sampled owner-style declarations:
- `absLinearLogSumExp_contDiff` in `Proposition_7_14`
- `absLinearLogSumExp_hessian_quadraticForm_eq` in `Proposition_7_14`
- `positiveDefMatrixNorm` in `Definition_7_23`
- `ConvexC1SeminormSmooth.dualNorm_gradient_sub_le` in `Chap02/Theorem_2_5`

Best owner abstraction:
- source-facing: the weighted `G`-norm Hessian and gradient estimates for `absLinearLogSumExp μ a`
- core/canonical: `absLinearLogSumExp μ a ∈ 𝓕[L, positiveDefMatrixNorm G.1 G.2]¹¹`
- bridge/view: the explicit Hessian quadratic-form bound and its source-facing dual-gradient
  Lipschitz corollary

Primitive data:
- the family `a : Fin m → E`
- the positive-definite matrix owner `G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}`
- the positive smoothing parameter `μ : {μ : ℝ // 0 < μ}`
- the weighted dual-norm bound on the vectors `a i`

Derived API:
- `ContDiff ℝ 2 (absLinearLogSumExp μ a)`, already owned by `Proposition_7_14`
- the weighted Hessian quadratic-form upper bound
- the owner-level smooth-convex membership theorem
- the source-facing weighted dual-gradient Lipschitz estimate

Source/core/bridge triage:
- source-facing: the weighted Hessian and gradient bounds
- core/canonical: the smooth-convex owner `𝓕[L, p]¹¹`
- bridge/view: the explicit quadratic-form estimate needed to enter that owner API

The previous conjunction theorem duplicated the upstream owner `absLinearLogSumExp_contDiff` and
attached the weighted-norm hypothesis `ha` to a smoothness statement that does not use it. This
refinement keeps only the genuinely new weighted estimates and routes the gradient conclusion
through the Chapter 2 owner API. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_15.lean
The pointwise dual matrix-norm bound gives the Hessian upper bound with constant
`ν² n / μ` and the corresponding smooth-convex membership and dual-gradient estimate. -/
#check (@_root_.absLinearLogSumExp_hessian_quadraticForm_le :
  ∀ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (μ : {μ : ℝ // 0 < μ}) (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n)
    (x h : EuclideanSpace ℝ (Fin n)),
    inner ℝ (hessian (absLinearLogSumExp μ a) x h) h ≤
      ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)) * ‖h‖[G] ^ 2)

#check (_root_.absLinearLogSumExp_hessian_quadraticForm_nonneg :
  ∀ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (μ : {μ : ℝ // 0 < μ}) (x h : EuclideanSpace ℝ (Fin n)),
    0 ≤ inner ℝ (hessian (absLinearLogSumExp μ a) x h) h)

#check (@_root_.absLinearLogSumExp_mem_F11_matrixNorm :
  ∀ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (μ : {μ : ℝ // 0 < μ}) (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n),
    absLinearLogSumExp μ a ∈
      𝓕[Real.toNNReal ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)), positiveDefMatrixNorm G.1 G.2]¹¹)

#check (@_root_.absLinearLogSumExp_dual_gradient_sub_le :
  ∀ {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) {ν : ℝ}
    (μ : {μ : ℝ // 0 < μ}) (ha : ∀ i, ‖a i‖[G,*] ≤ ν * Real.sqrt n)
    (x y : EuclideanSpace ℝ (Fin n)),
    ‖∇ (absLinearLogSumExp μ a) x - ∇ (absLinearLogSumExp μ a) y‖[G,*] ≤
      ((ν ^ 2 * (n : ℝ)) / (μ : ℝ)) * ‖x - y‖[G])
