/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_8
import ReasLib.Analysis.Convex.UniformConvexity.FirstOrder

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {Q : Set E} {d : E → ℝ} {p σp : ℝ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Lemma_4_2_2.lean
Lemma 4.2.2 bounds the Bregman gap between feasible points of a degree-`p` uniformly convex
function on a real Hilbert space by the dual power of the norm of the difference of their
canonical within-set gradients. The power modulus is `r ↦ (1 / p) * σp * r ^ p`.
The estimate uses the lower tangent at `y` and scaled Young's inequality. The comparison
inequality allows the tangent model at `x` to use an arbitrary vector while retaining a
within-set gradient at `y`. -/
#check (_root_.UniformConvexOn.tangent_gap_le_gradientWithin_sub_rpow :
  UniformConvexOn Q (uniformConvexPowerModulus σp p) d → 1 < p → 0 < σp →
    ∀ {x y : E}, x ∈ Q → y ∈ Q →
      DifferentiableWithinAt ℝ d Q x → DifferentiableWithinAt ℝ d Q y →
        d y - d x - inner ℝ (gradientWithin d Q x) (y - x) ≤
          ((p - 1) / p) * Real.rpow (1 / σp) (1 / (p - 1)) *
            Real.rpow ‖gradientWithin d Q y - gradientWithin d Q x‖ (p / (p - 1)))
