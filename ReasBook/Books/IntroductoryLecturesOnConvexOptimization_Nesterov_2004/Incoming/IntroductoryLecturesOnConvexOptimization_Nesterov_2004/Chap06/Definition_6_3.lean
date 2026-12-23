/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Normed.StrongDual

open Metric

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_3.lean
Definition 6.3: the textbook operator norm `‖A‖_{1,2}` of a dual-valued map
`A : E₁ → E₂*` is the canonical ambient norm on `E₁ →L[ℝ] StrongDual ℝ E₂`. -/
#check (_root_.ContinuousLinearMap.opNorm : (E₁ →L[ℝ] StrongDual ℝ E₂) → ℝ)

/- The one-sphere formula takes the supremum of the codomain norms of `A x` over
the domain unit sphere. The signed pairing formulation below expands each codomain
norm using the target unit sphere. The closed-unit-ball dual norm and the two-ball
seminorm pairing formula are related views of the same norm in their respective
settings. -/
#check (_root_.ContinuousLinearMap.sSup_sphere_eq_norm :
  ∀ A : E₁ →L[ℝ] StrongDual ℝ E₂, sSup ((fun x ↦ ‖A x‖) '' sphere (0 : E₁) 1) = ‖A‖)

section

variable [Nontrivial E₂]

#check (_root_.StrongDual.exists_gt_eval_on_unitSphere :
  ∀ (s : StrongDual ℝ E₂) {b : ℝ}, b < ‖s‖ → ∃ u : E₂, u ∈ sphere (0 : E₂) 1 ∧ b < s u)

end

#check (_root_.StrongDual.norm_eq_sSup_eval_unitSphere :
  ∀ s : StrongDual ℝ E₂, ‖s‖ = sSup (s '' sphere (0 : E₂) 1))

#check (_root_.ContinuousLinearMap.bddAbove_dualPairing_unitSpheres :
  ∀ A : E₁ →L[ℝ] StrongDual ℝ E₂,
    BddAbove ((fun xu : E₁ × E₂ ↦ A xu.1 xu.2) '' Set.prod (sphere (0 : E₁) 1) (sphere (0 : E₂) 1)))

/- When both spaces are finite-dimensional and nontrivial, the two unit spheres
are nonempty and compact, so the supremum of the continuous pairing is a maximum.
An alternative derivation in the nontrivial case uses the closed-unit-ball formula
for each dual functional, radial rescaling to the unit sphere, and identification
of the iterated supremum with the supremum over the product of unit spheres. -/
#check (_root_.ContinuousLinearMap.norm_eq_sSup_dualPairing_unitSpheres :
  ∀ A : E₁ →L[ℝ] StrongDual ℝ E₂,
    ‖A‖ = sSup ((fun xu : E₁ × E₂ ↦ A xu.1 xu.2) '' Set.prod (sphere (0 : E₁) 1) (sphere (0 : E₂) 1)))
