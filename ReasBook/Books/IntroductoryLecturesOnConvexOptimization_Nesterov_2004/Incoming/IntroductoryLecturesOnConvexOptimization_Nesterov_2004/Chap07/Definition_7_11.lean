/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_44
import ReasLib.Analysis.Convex.SupportFunction.Radii

open scoped SupportFunction

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_11.lean
Definition 7.11 associates to the convex body `Q₂` the relative-scale ratio of its support
function `F(v) = max_{u ∈ Q₂} ⟪v, u⟫`. The ratio `α(F) = γ₀(F) / γ₁(F)` compares the inner
and outer Euclidean radii of the whole-space subdifferential `∂F(0)`, using positive radii of
closed balls centered at zero. The textbook hypothesis `0 ∈ interior Q₂` concerns positivity
and nondegeneracy. The defining quotient is available for every convex body.
-/
#check (@_root_.ConvexBody.relativeScaleRatio :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → ℝ)

#check (@_root_.ConvexBody.supportFunctionReal :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → E → ℝ)

#check (@_root_.ConvexBody.supportFunctionReal_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q2 : ConvexBody E) (v : E),
    Q2.supportFunctionReal v = (ξ[(Q2 : Set E)] v).toReal)

#check (@_root_.ConvexBody.supportFunctionSubdifferentialAtZero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → Set E)

#check (@_root_.ConvexBody.mem_supportFunctionSubdifferentialAtZero_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q2 : ConvexBody E} {g : E},
    g ∈ Q2.supportFunctionSubdifferentialAtZero ↔
      ∀ y : E, Q2.supportFunctionReal y ≥ Q2.supportFunctionReal 0 + inner ℝ g (y - 0))

#check (@_root_.ConvexBody.gammaZeroRadii :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → Set ℝ)

#check (@_root_.ConvexBody.mem_gammaZeroRadii_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q2 : ConvexBody E} {r : ℝ},
    r ∈ Q2.gammaZeroRadii ↔
      0 < r ∧ Metric.closedBall (0 : E) r ⊆ Q2.supportFunctionSubdifferentialAtZero)

#check (@_root_.ConvexBody.gammaOneRadii :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → Set ℝ)

#check (@_root_.ConvexBody.mem_gammaOneRadii_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q2 : ConvexBody E} {r : ℝ},
    r ∈ Q2.gammaOneRadii ↔
      0 < r ∧ Q2.supportFunctionSubdifferentialAtZero ⊆ Metric.closedBall (0 : E) r)

#check (@_root_.ConvexBody.gammaZero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → ℝ)

#check (@_root_.ConvexBody.gammaZero_eq_sSup :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q2 : ConvexBody E),
    Q2.gammaZero = sSup Q2.gammaZeroRadii)

#check (@_root_.ConvexBody.gammaOne :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → ℝ)

#check (@_root_.ConvexBody.gammaOne_eq_sInf :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q2 : ConvexBody E),
    Q2.gammaOne = sInf Q2.gammaOneRadii)

#check (@_root_.ConvexBody.relativeScaleRatio_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q2 : ConvexBody E),
    Q2.relativeScaleRatio = Q2.gammaZero / Q2.gammaOne)

#check (@_root_.ConvexBody.relativeScaleRatio_pos_and_le_one :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Q2 : ConvexBody E),
    0 < Q2.gammaZero → Q2.gammaZero ≤ Q2.gammaOne →
      0 < Q2.relativeScaleRatio ∧ Q2.relativeScaleRatio ≤ 1)
