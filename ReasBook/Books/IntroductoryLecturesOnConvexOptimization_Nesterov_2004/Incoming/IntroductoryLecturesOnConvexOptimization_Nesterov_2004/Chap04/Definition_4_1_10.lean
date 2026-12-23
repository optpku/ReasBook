/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_8
import ReasLib.Optimization.ConvexChangeOfVariables

noncomputable section

universe u

open scoped LevelSetNotation

namespace NonlinearConvexTransformation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonlinear convex transformation can be used as its transformed objective `f = φ ∘ u`. -/
instance instCoeFun : CoeFun (NonlinearConvexTransformation E) (fun _ ↦ E → ℝ) where
  coe problem := problem.objective

/-- A nonlinear convex transformation evaluates as its transformed objective. -/
@[simp] theorem coe_apply (problem : NonlinearConvexTransformation E) (x : E) :
    problem x = problem.objective x :=
  rfl

end NonlinearConvexTransformation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_10.lean
Definition 4.1.10: a nonlinear change of variables for convex minimization, with a
chosen global minimizer and the attained derivative-norm and distance maxima on the
controlling level set through the image of the starting point.
-/
#check (@_root_.NonlinearConvexTransformation :
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E], Type u)

#check (@_root_.NonlinearConvexTransformation.mk :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E ≃ E) (φ : E → ℝ) (x0 : E) (_ : ConvexOn ℝ Set.univ φ)
    (_ :
      ∀ {z : E}, z ∈ (𝓛[φ]((φ (u x0))) : Set E) → DifferentiableAt ℝ u.symm z)
    (uStar : E) (_ : IsMinOn φ Set.univ uStar) (sigma : ℝ)
    (_ :
      IsGreatest ((fun z : E ↦ ‖fderiv ℝ u.symm z‖) '' (𝓛[φ]((φ (u x0))) : Set E)) sigma)
    (D : ℝ)
    (_ :
      IsGreatest ((fun z : E ↦ ‖z - uStar‖) '' (𝓛[φ]((φ (u x0))) : Set E)) D),
    NonlinearConvexTransformation E)

#check (@_root_.NonlinearConvexTransformation.u :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → E ≃ E)

#check (@_root_.NonlinearConvexTransformation.φ :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → E → ℝ)

#check (@_root_.NonlinearConvexTransformation.x0 :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → E)

#check (@_root_.NonlinearConvexTransformation.φ_convex :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E), ConvexOn ℝ Set.univ problem.φ)

#check (@_root_.NonlinearConvexTransformation.u_symm_differentiableAt_controllingLevelSet :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E) {z : E},
    z ∈ (𝓛[problem.φ]((problem.φ (problem.u problem.x0))) : Set E) → DifferentiableAt ℝ problem.u.symm z)

#check (@_root_.NonlinearConvexTransformation.uStar :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → E)

#check (@_root_.NonlinearConvexTransformation.isMinOn_uStar :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E), IsMinOn problem.φ Set.univ problem.uStar)

#check (@_root_.NonlinearConvexTransformation.sigma :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → ℝ)

#check (@_root_.NonlinearConvexTransformation.sigma_isGreatest :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E),
    IsGreatest ((fun z : E ↦ ‖fderiv ℝ problem.u.symm z‖) ''
      (𝓛[problem.φ]((problem.φ (problem.u problem.x0))) : Set E)) problem.sigma)

#check (@_root_.NonlinearConvexTransformation.D :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → ℝ)

#check (@_root_.NonlinearConvexTransformation.D_isGreatest :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E),
    IsGreatest ((fun z : E ↦ ‖z - problem.uStar‖) ''
      (𝓛[problem.φ]((problem.φ (problem.u problem.x0))) : Set E)) problem.D)

#check (@_root_.NonlinearConvexTransformation.objective :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → E → ℝ)

#check (@_root_.NonlinearConvexTransformation.objective_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E) (x : E),
    problem.objective x = problem.φ (problem.u x))

#check (@_root_.NonlinearConvexTransformation.u_symm_differentiableOn_controllingLevelSet :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E),
    DifferentiableOn ℝ problem.u.symm (𝓛[problem.φ]((problem.φ (problem.u problem.x0))) : Set E))

#check (@_root_.NonlinearConvexTransformation.norm_fderiv_u_symm_le_sigma :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E) {z : E},
    z ∈ (𝓛[problem.φ]((problem.φ (problem.u problem.x0))) : Set E) → ‖fderiv ℝ problem.u.symm z‖ ≤ problem.sigma)

#check (@_root_.NonlinearConvexTransformation.norm_sub_uStar_le_D :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E) {z : E},
    z ∈ (𝓛[problem.φ]((problem.φ (problem.u problem.x0))) : Set E) → ‖z - problem.uStar‖ ≤ problem.D)

#check (@_root_.NonlinearConvexTransformation.xStar :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    NonlinearConvexTransformation E → E)

#check (@_root_.NonlinearConvexTransformation.isMinOn_xStar :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (problem : NonlinearConvexTransformation E), IsMinOn problem Set.univ problem.xStar)
