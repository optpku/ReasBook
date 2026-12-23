/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5
import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped Gradient SmoothConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_17.lean
For a whole-space convex objective on a real Hilbert space with an everywhere witnessed,
`L`-Lipschitz gradient and global minimizer `xStar`, the gradient pairing with `x - xStar`
bounds `(1 / L) ‖∇ f x‖²` from below. The textbook finite-dimensional statement follows
from the specialization using `f ∈ 𝓕[L, normSeminorm ℝ E]¹¹`.

Proof sketch: if `0 < L`, first derive the quadratic lower bound `(2.1.10)` from the canonical
convex lower-tangent inequality and the quadratic upper Taylor bound coming from the
Lipschitz-gradient hypothesis, then add the two orientations to obtain the usual cocoercivity
inequality. Since a global minimizer is stationary, specializing that cocoercive bound to
`(x, xStar)` yields the result. If `L = 0`, the gradient field is constant, and stationarity at
`xStar` forces `∇ f x = 0`.
-/
#check (_root_.ConvexOn.inv_mul_gradient_norm_sq_le_inner_of_isMinOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ},
    ConvexOn ℝ Set.univ f →
    (∀ x : E, HasGradientAt f (∇ f x) x) →
    LipschitzWith L (∇ f) →
    ∀ {xStar : E}, IsMinOn f Set.univ xStar →
      ∀ x : E, (1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ) ≤ inner ℝ (∇ f x) (x - xStar))

namespace ConvexC1SeminormSmooth

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : NNReal} {f : E → ℝ}

/-- For an objective in the finite-dimensional smooth convex class with respect to the
ambient norm, the gradient pairing with the displacement from a global minimizer bounds
the squared gradient norm from below with coefficient `1 / L`. -/
theorem inv_mul_gradient_norm_sq_le_inner_of_isMinOn
    (hf : f ∈ 𝓕[L, normSeminorm ℝ E]¹¹)
    {xStar : E} (hxStar : IsMinOn f Set.univ xStar)
    (x : E) :
    (1 / (L : ℝ)) * ‖∇ f x‖ ^ (2 : ℕ) ≤ inner ℝ (∇ f x) (x - xStar) :=
  _root_.ConvexOn.inv_mul_gradient_norm_sq_le_inner_of_isMinOn
    hf.convexOn hf.hasGradientAt hf.gradient_lipschitz hxStar x

end ConvexC1SeminormSmooth
