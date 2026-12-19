/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 381–382.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Basic

open scoped Gradient NewtonDecrement HessianLocalNorm
open InnerProductSpace

noncomputable section

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An infinite orbit of (5.3.29). The stopping index is deliberately absent. -/
structure BarrierPathFollowingOrbit
    {dom : Set E} (c : E) (F : E → ℝ) (ν : NNReal)
    [IsSelfConcordantBarrierOnWith dom ν F]
    (x0 : dom) (β γ : ℝ) where
  /-- The scalar path parameters `t₀, t₁, t₂, ...`. -/
  t : ℕ → ℝ
  /-- The primal iterates `x₀, x₁, x₂, ...`. -/
  x : ℕ → E
  /-- Every iterate stays in the barrier domain. -/
  mem_domain : ∀ k : ℕ, x k ∈ dom
  /-- The Hessian at each iterate is nondegenerate, so the local dual norms and inverse-Hessian
  correction are defined. -/
  hessian_nondegenerate : ∀ k : ℕ, (fderiv ℝ (∇ F) (x k)).det ≠ 0
  /-- The scheme starts from `t₀ = 0`. -/
  t_zero : t 0 = 0
  /-- The initial iterate is the prescribed point `x₀`. -/
  x_zero : x 0 = x0
  /-- The starting point satisfies the initial centering condition
  `‖∇ F(x₀)‖*_(x₀) ≤ β`. -/
  initial_centering :
    hessianDualNormVector F (x 0) (hessian_nondegenerate 0) (∇ F (x 0)) ≤ β
  /-- The scalar update is `tₖ₊₁ = tₖ + γ / ‖c‖*_(xₖ)`. -/
  t_step :
    ∀ k : ℕ,
      t (k + 1) =
        t k + γ / barrierPathFollowingObjectiveNorm F c (x k) (hessian_nondegenerate k)
  /-- The iterate update is the intermediate Newton correction for the shifted gradient
  `tₖ₊₁ c + ∇ F(xₖ)`. -/
  x_step :
    ∀ k : ℕ,
      x (k + 1) =
        x k -
          (1 /
            (1 + selfConcordantNewtonShift SelfConcordantNewtonVariant.intermediate 1
              (barrierPathFollowingResidualNorm F c (t (k + 1)) (x k)
                (hessian_nondegenerate k)))) •
            (hessian F (x k)).inverse
              ((t (k + 1)) • c + ∇ F (x k))

/-- Forget a previously certified stopping index. -/
def BarrierPathFollowingScheme.toOrbit {D : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith D ν F] {c : E} {x₀ : D} {β γ ε : ℝ}
    (p : BarrierPathFollowingScheme c F ν x₀ β γ ε) :
    BarrierPathFollowingOrbit c F ν x₀ β γ :=
  ⟨p.t,p.x,p.mem_domain,p.hessian_nondegenerate,p.t_zero,p.x_zero,p.initial_centering,
    p.t_step,p.x_step⟩
