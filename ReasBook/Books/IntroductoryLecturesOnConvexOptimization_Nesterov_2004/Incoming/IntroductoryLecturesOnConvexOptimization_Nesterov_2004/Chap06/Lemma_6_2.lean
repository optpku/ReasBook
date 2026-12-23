/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Theorem_6_1
import ReasLib.Analysis.Convex.RegularizedMax.Gradient

universe u v

/-
Lemma 6.2 lies in the chapter's prox-function smoothing / first-order smoothness domain.

Sampled owner-style declarations:
- `smoothedPrimalObjective` in `Definition_6_30`, the chapter's canonical regularized-max
  smoothing owner, specialized in `Theorem_6_1` to zero smooth part;
- `ContinuousLinearMap.flip` in `Proposition_6_3`, the chapter's canonical transpose owner for
  `A : E₁ →L[ℝ] StrongDual ℝ E₂`;
- `nesterovSmoothedObjective_hasFDerivAt` in `Theorem_6_1`, the canonical derivative identification for
  the smoothed objective;
- `smoothedObjective_gradient_lipschitz` in `Theorem_6_1`, the chapter's canonical Lipschitz
  smoothness theorem for the derivative selection.

Best owner abstraction:
- source-facing: the prox-smoothed objective `f_μ` defined by regularized maximization over the
  feasible dual set;
- core/canonical: `smoothedPrimalObjective A Q 0 phiHat d2 μ` together with `A.flip`,
  `nesterovSmoothedObjective_hasFDerivAt` and `smoothedObjective_gradient_lipschitz`;
- bridge/view: this numbered lemma file checks the full types of the two shared theorems.

Primitive data:
- the linear map `A`;
- the feasible set `Q`, dual penalty `phiHat`, prox-function `d2`, and smoothing parameter `μ`;
- the maximizer selection `uMu`;
- the positivity, closed-convex, differentiability, and strong-convexity hypotheses already
  required by `Theorem_6_1`.

Derived API:
- the canonical transpose field `x ↦ A.flip (uMu x)`;
- the derivative identification `nesterovSmoothedObjective_hasFDerivAt`;
- the Lipschitz smoothness theorem `smoothedObjective_gradient_lipschitz`.

Source/core/bridge triage:
- source-facing: Lemma 6.2's smoothness statement for the prox-smoothed objective;
- core/canonical: `A.flip`, `nesterovSmoothedObjective_hasFDerivAt`, and
  `smoothedObjective_gradient_lipschitz`;
- bridge/view: the two typed checks below.

The previous version introduced an averaging-based Euclidean-ball smoothing operator. That was a
different construction from the chapter's structured prox-smoothing objective and duplicated the
existing owner theorem. The typed checks reference the shared theorems for the
derivative identification for `f_μ` and the Lipschitz estimate for the canonical field
`x ↦ A.flip (uMu x)`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_2.lean
The zero-offset prox-smoothed objective has derivative `A.flip (uMu x)` at each `x`.
This derivative field is globally Lipschitz with constant `‖A‖² / μ`.
-/
#check (_root_.nesterovSmoothedObjective_hasFDerivAt :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (uMu : E₁ → E₂)
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ y, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ y)
    (huMu : ∀ y, uMu y ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ y)
    (x : E₁),
    HasFDerivAt (smoothedPrimalObjective A Q 0 phiHat d2 μ) (A.flip (uMu x)) x)

#check (_root_.smoothedObjective_gradient_lipschitz :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) {μ : ℝ}
    (uMu : E₁ → E₂)
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (hQ_nonempty : Q.Nonempty)
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (hphi_closed : ClosedConvexOn Q (fun u ↦ (phiHat u : WithTop ℝ)))
    (hd2_contDiff : ContDiffOn ℝ 1 d2 Q)
    (hd2_strong : StrongConvexOn Q 1 d2)
    (hμ : 0 < μ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (huMu : ∀ x, uMu x ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x),
    LipschitzWith (Real.toNNReal ((1 / μ) * ‖A‖ ^ (2 : ℕ))) (fun x ↦ A.flip (uMu x)))
