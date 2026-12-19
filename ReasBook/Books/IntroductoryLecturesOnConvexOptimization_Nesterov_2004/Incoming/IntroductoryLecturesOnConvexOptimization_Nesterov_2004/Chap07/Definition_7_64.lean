/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.LogPerspective

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_64.lean
Definition 7.64 defines the dual objective `η(τ, v) = -1 - log τ + τ ψ⋆(τ⁻¹ • v)`
on the pairs with `0 < τ` and `τ⁻¹ • v ∈ Ω`.
-/
#check (@_root_.log_perspective_dual_objective :
  ∀ {E : Type u} [SMul ℝ E] {Ω : Set E},
    (Ω → ℝ) → {w : ℝ × E // 0 < w.1 ∧ w.1⁻¹ • w.2 ∈ Ω} → ℝ)

/- This coordinate evaluation law covers both `dualObjectiveViaPerspectiveTransform_def`
and `dualObjectiveViaPerspectiveTransform_apply`. -/
#check (@_root_.log_perspective_dual_objective_apply :
  ∀ {E : Type u} [SMul ℝ E] {Ω : Set E} (ψStar : Ω → ℝ) (τ : ℝ) (v : E)
    (hτ : 0 < τ) (hmem : τ⁻¹ • v ∈ Ω),
    _root_.log_perspective_dual_objective ψStar ⟨(τ, v), ⟨hτ, hmem⟩⟩ =
      -1 - Real.log τ + τ * ψStar ⟨τ⁻¹ • v, hmem⟩)
