/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import ReasLib.Analysis.Convex.UniformConvexity.FirstOrder

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_8.lean
Definition 4.2.8 concerns a closed convex set `Q` and a function `d` differentiable on `Q`
in a real Hilbert space. For real `p ≥ 2`, one positive coefficient `σp` must give the
first-order lower support with remainder `(1 / p) * σp * ‖y - x‖^p` for all `x, y ∈ Q`,
using the within-set gradient at `x`. The fixed-modulus Jensen condition
`UniformConvexOn Q (uniformConvexPowerModulus σp p) d` gives a one-way implication to the
corresponding first-order bound, first with an explicit within-set gradient witness and
then with `gradientWithin` at a point of within-set differentiability. -/
#check (_root_.HasUniformConvexPowerSupport : Set E → ℝ → (E → ℝ) → Prop)

#check (_root_.uniformConvexPowerModulus : ℝ → ℝ → ℝ → ℝ)

variable {Q : Set E} {p : ℝ} {d : E → ℝ}

#check (_root_.UniformConvexOn.lower_tangent_power_of_hasGradientWithinAt :
  ∀ {σp : ℝ}, UniformConvexOn Q (uniformConvexPowerModulus σp p) d →
    ∀ (x : E), x ∈ Q → ∀ (g : E), HasGradientWithinAt d g Q x →
      ∀ (y : E), y ∈ Q →
        d y ≥ d x + inner ℝ g (y - x) + uniformConvexPowerModulus σp p ‖y - x‖)

#check (_root_.UniformConvexOn.lower_tangent_power :
  ∀ {σp : ℝ}, UniformConvexOn Q (uniformConvexPowerModulus σp p) d →
    ∀ (x : E), x ∈ Q → DifferentiableWithinAt ℝ d Q x →
      ∀ (y : E), y ∈ Q →
        d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
          uniformConvexPowerModulus σp p ‖y - x‖)

#check (_root_.hasUniformConvexPowerSupport_iff :
  HasUniformConvexPowerSupport Q p d ↔
    2 ≤ p ∧ IsClosed Q ∧ Convex ℝ Q ∧ DifferentiableOn ℝ d Q ∧
      ∃ σp > 0,
        ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
          d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
            uniformConvexPowerModulus σp p ‖y - x‖)

#check (_root_.HasUniformConvexPowerSupport.lowerTangentPowerFact :
  HasUniformConvexPowerSupport Q p d →
    Fact (∃ σp > 0,
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
          uniformConvexPowerModulus σp p ‖y - x‖))

#check (_root_.uniformConvexOn_imp_lower_tangent_power :
  ∀ {σp : ℝ}, DifferentiableOn ℝ d Q →
    UniformConvexOn Q (uniformConvexPowerModulus σp p) d →
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        d y ≥ d x + inner ℝ (gradientWithin d Q x) (y - x) +
          uniformConvexPowerModulus σp p ‖y - x‖)

#check (_root_.hasUniformConvexPowerSupport_of_uniformConvexOn :
  IsClosed Q → DifferentiableOn ℝ d Q →
    (2 ≤ p ∧ ∃ σp > 0, UniformConvexOn Q (uniformConvexPowerModulus σp p) d) →
      HasUniformConvexPowerSupport Q p d)
