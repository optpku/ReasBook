/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_3_2

import ReasLib.Analysis.Convex.SelfConcordance.BarrierParameter

open scoped Gradient

universe u

/- Proposition 5.3.3 lies in the Chapter 5 barrier-parameter / local-Hessian-norm domain.

Sampled owner-style declarations in this domain:
* `IsSelfConcordantBarrierOnWith.barrier_parameter_bound` in `Definition_5_3_2`, the source
  owner inequality for a `ν`-self-concordant barrier;
* `hessianLocalNorm` and the notation `‖u‖[F; x]` in `Definition_5_1_1`, the chapter owner for
  the Hessian-induced local norm;
* `hessianLocalNorm_def` in `Definition_5_1_1`, the canonical owner expansion;
* `sublevelLogBarrier_hessian_quadraticForm_ge_gradient_sq` in `Theorem_5_1_4`, the earlier
  quadratic-form inequality in the same Chapter 5 differential domain.

Source/core/bridge triage:
* source-facing: the fixed-point barrier inequality at `x`;
* core/canonical: the Hessian local norm `‖u‖[F; x]`;
* bridge/view: `hessianLocalNorm_def` together with `Real.sq_sqrt`, which recovers
  `inner ℝ u (hessian F x u)` from that owner.

Primitive data:
* a function `F`;
* a barrier parameter `ν`;
* a base point `x`.
* pointwise Hessian positivity at `x`.

Derived API:
* the equivalent local-norm-square estimate
  `⟪∇ F(x), u⟫² ≤ ν ‖u‖[F; x]^2`;
* the raw Hessian-quadratic-form presentation, recovered canonically from
  `hessianLocalNorm_def`.

This proposition therefore keeps the source-facing left-hand side from
`IsSelfConcordantBarrierOnWith.barrier_parameter_bound`, but refines the right-hand side to the
chapter notation `‖u‖[F; x]` for the Hessian local norm. For self-concordant barrier
applications, Hessian positivity is supplied by `IsSelfConcordantOnWith.hessian_isPositive`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_3_3.lean
At a fixed point with positive semidefinite Hessian, the barrier bound for all directions
is equivalent to the corresponding squared gradient bound with the Hessian local norm. -/
#check (@_root_.barrier_parameter_bound_iff_gradient_inner_sq_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} {ν : NNReal} {x : E}, (hessian F x).IsPositive →
    ((∀ u : E, 2 * inner ℝ (∇ F x) u - inner ℝ u (hessian F x u) ≤ (ν : ℝ)) ↔
      ∀ u : E, (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤
        (ν : ℝ) * (ConvexAnalysis.hessianLocalNorm F x u) ^ (2 : ℕ)))
