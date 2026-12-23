/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_10
import ReasLib.Optimization.ConditionNumber.HigherOrder

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped DegreeConditioning

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_11.lean
The global degree-`p` condition number is `γ_p(f) = σ_p(f) / L_p(f)`. Here `σ_p(f)` is
the real supremum of the nonempty, bounded-above set of positive whole-space
uniform-convexity coefficients for the normalized power modulus. The quantity `L_p(f)` is
the nonnegative infimum over global Lipschitz bounds for the Taylor coefficient at natural
order `p - 1`, with the Taylor series defined through that order as in Definition 4.2.10.
The quotient assumes that a finite Lipschitz bound exists and that this infimum is positive.
-/
#check (@_root_.conditionNumberOfDegree E _ _ :
  ∀ (f : E → ℝ) (p : ℕ) [HasUniformConvexityParameterOfDegree p f]
    [HasIteratedFDerivLipschitzConstantOfDegree p f]
    [HasPositiveIteratedFDerivLipschitzConstantOfDegree p f],
    ℝ)

#check (@_root_.conditionNumberOfDegree_eq_ratio E _ _ :
  ∀ (f : E → ℝ) (p : ℕ) [HasUniformConvexityParameterOfDegree p f]
    [HasIteratedFDerivLipschitzConstantOfDegree p f]
    [HasPositiveIteratedFDerivLipschitzConstantOfDegree p f],
    γ[p](f) = σ[p](f) / L[p](f))

#check (@_root_.HasIteratedFDerivLipschitzConstantOfDegree E _ _ :
  ℕ → (E → ℝ) → Prop)

#check (@_root_.HasIteratedFDerivLipschitzConstantOfDegree.of_constant E _ _ :
  ∀ {L : NNReal} {p : ℕ} {f : E → ℝ},
    f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ →
    HasIteratedFDerivLipschitzConstantOfDegree p f)

#check (@_root_.HasIteratedFDerivLipschitzConstantOfDegree.of_exists E _ _ :
  ∀ {p : ℕ} {f : E → ℝ},
    (∃ L : NNReal, f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ) →
    HasIteratedFDerivLipschitzConstantOfDegree p f)

#check (@_root_.HasIteratedFDerivLipschitzConstantOfDegree.contDiff E _ _ :
  ∀ {p : ℕ} {f : E → ℝ} [HasIteratedFDerivLipschitzConstantOfDegree p f],
    ContDiff ℝ (p - 1 : ℕ) f)

#check (@_root_.HasIteratedFDerivLipschitzConstantOfDegree.norm_sub_le E _ _ :
  ∀ {L : NNReal} {p : ℕ} {f : E → ℝ},
    f ∈ taylorCoeffLipschitzClass (p - 1) (p - 1) L Set.univ →
    ∀ x y : E, ‖iteratedFDeriv ℝ (p - 1) f x - iteratedFDeriv ℝ (p - 1) f y‖ ≤ (L : ℝ) * ‖x - y‖)

#check (@_root_.iteratedFDerivLipschitzConstantOfDegree E _ _ :
  ∀ (f : E → ℝ) (p : ℕ)
    [HasIteratedFDerivLipschitzConstantOfDegree p f], NNReal)

#check (@_root_.HasPositiveIteratedFDerivLipschitzConstantOfDegree E _ _ :
  ∀ (p : ℕ) (f : E → ℝ)
    [HasIteratedFDerivLipschitzConstantOfDegree p f], Prop)

#check (@_root_.HasPositiveIteratedFDerivLipschitzConstantOfDegree.lipschitzConstant_pos E _ _ :
  ∀ {p : ℕ} {f : E → ℝ}
    [HasIteratedFDerivLipschitzConstantOfDegree p f]
    [HasPositiveIteratedFDerivLipschitzConstantOfDegree p f],
    0 < (iteratedFDerivLipschitzConstantOfDegree f p : ℝ))

#check (@_root_.HasUniformConvexityParameterOfDegree E _ _ :
  ℕ → (E → ℝ) → Prop)

#check (@_root_.HasUniformConvexityParameterOfDegree.nonempty E _ _ :
  ∀ {p : ℕ} {f : E → ℝ} [HasUniformConvexityParameterOfDegree p f],
    Set.Nonempty
      {σ : ℝ | 0 < σ ∧ UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f})

#check (@_root_.uniformConvexityParameterOfDegree E _ _ :
  ∀ (f : E → ℝ) (p : ℕ) [HasUniformConvexityParameterOfDegree p f], ℝ)

#check (@_root_.HasUniformConvexityParameterOfDegree.le_uniformConvexityParameterOfDegree E _ _ :
  ∀ {p : ℕ} {f : E → ℝ} [HasUniformConvexityParameterOfDegree p f]
    {σ : ℝ},
    0 < σ → UniformConvexOn Set.univ (uniformConvexPowerModulus σ (p : ℝ)) f →
    σ ≤ uniformConvexityParameterOfDegree f p)

#check (@_root_.HasUniformConvexityParameterOfDegree.uniformConvexityParameterOfDegree_pos E _ _ :
  ∀ {p : ℕ} {f : E → ℝ} [HasUniformConvexityParameterOfDegree p f],
    0 < uniformConvexityParameterOfDegree f p)
