/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Convex.SelfConcordance.SublevelBarrier

open scoped Gradient HessianLocalNorm

universe u

variable {E : Type u}

/-- Theorem 5.1.4 (1): on the strict sublevel set `{x | f x < β}`, the logarithmic barrier
`x ↦ -log (β - f x)` is well defined because its argument is positive. -/
-- Proof sketch: if `f x < β`, then `0 < β - f x`; this is exactly the positivity needed for
-- `Real.log (β - f x)`.
theorem sublevelLogBarrier_arg_pos_of_mem_domain
    (f : E → ℝ) (β : ℝ) {x : E} (hx : f x < β) :
    0 < β - f x :=
  sub_pos_of_lt hx

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {dom : Set E} {Mf : NNReal} {f : E → ℝ}

namespace IsSelfConcordantOnWith

/-- Theorem 5.1.4 (2): at every point of the strict sublevel set `{x | f x < β}` inside the
domain of a self-concordant function, the Hessian quadratic form of `x ↦ -log (β - f x)`
dominates the square of the gradient pairing. -/
theorem sublevelLogBarrier_hessian_quadraticForm_ge_gradient_sq
    (hself : IsSelfConcordantOnWith dom Mf f) (β : ℝ) {x h : E}
    (hx : x ∈ dom) (hβ : f x < β) :
    inner ℝ h (hessian (sublevelLogBarrier f β) x h) ≥
      (inner ℝ (∇ (sublevelLogBarrier f β) x) h) ^ (2 : ℕ) :=
  (iff_canonical.mp hself).sublevelLogBarrier_hessian_quadraticForm_ge_gradient_sq β hx hβ

/-- Theorem 5.1.4 (2), owner-level bridge: for a self-concordant input, the square of the
gradient pairing of `x ↦ -log (β - f x)` is bounded by the square of the canonical Hessian local
norm. -/
theorem sublevelLogBarrier_gradient_inner_sq_le
    (hself : IsSelfConcordantOnWith dom Mf f) (β : ℝ) {x h : E}
    (hx : x ∈ dom) (hβ : f x < β) :
    (inner ℝ (∇ (sublevelLogBarrier f β) x) h) ^ (2 : ℕ) ≤
      ‖h‖[sublevelLogBarrier f β; x] ^ (2 : ℕ) :=
  (iff_canonical.mp hself).sublevelLogBarrier_gradient_inner_sq_le β hx hβ

/-- Theorem 5.1.4: the squared local norm of the sublevel barrier is the normalized
sum of the source Hessian term and the squared normalized gradient pairing. -/
theorem sublevel_barrier_local_norm_sq
    (hself : IsSelfConcordantOnWith dom Mf f) (β : ℝ) {x u : E}
    (hx : x ∈ dom) (hβ : f x < β) :
    ‖u‖[sublevelLogBarrier f β; x] ^ (2 : ℕ) =
      secondDirectionalDerivative f x u / (β - f x) +
        (inner ℝ (∇ f x) u) ^ (2 : ℕ) / (β - f x) ^ (2 : ℕ) :=
  (iff_canonical.mp hself).sublevelLogBarrier_local_norm_sq β hx hβ

/-- Theorem 5.1.4: the third directional derivative of the sublevel barrier is the
normalized cubic combination of the source gradient, Hessian, and third derivative data. -/
theorem sublevel_barrier_third_deriv_formula
    (hself : IsSelfConcordantOnWith dom Mf f) (β : ℝ) {x u : E}
    (hx : x ∈ dom) (hβ : f x < β) :
    thirdDirectionalDerivative (sublevelLogBarrier f β) x u =
      thirdDirectionalDerivative f x u / (β - f x) +
        3 * (inner ℝ (∇ f x) u / (β - f x)) *
          (secondDirectionalDerivative f x u / (β - f x)) +
        2 * (inner ℝ (∇ f x) u / (β - f x)) ^ (3 : ℕ) :=
  (iff_canonical.mp hself).sublevelLogBarrier_third_deriv β hx hβ

end IsSelfConcordantOnWith

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_1_4.lean
Theorem 5.1.4 (3) gives the quantitative self-concordance constant for the strict-sublevel barrier. -/
#check (_root_.ConvexAnalysis.IsSelfConcordantOnWith.sublevelLogBarrier :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ},
    ConvexAnalysis.IsSelfConcordantOnWith dom Mf f →
      ∀ (β fStar : ℝ), (∀ ⦃x : E⦄, x ∈ dom → fStar ≤ f x) →
        ConvexAnalysis.IsSelfConcordantOnWith
          {x : E | x ∈ dom ∧ f x < β}
          (NNReal.sqrt (1 + Mf ^ (2 : ℕ) * Real.toNNReal (β - fStar)))
          (sublevelLogBarrier f β))

/-- Theorem 5.1.4 (3): if `f` is bounded below on `dom` by `f*`, then the barrier
`x ↦ -log (β - f x)` is self-concordant on `{x ∈ dom | f x < β}` with constant
`sqrt (1 + M_f^2 * (β - f*))`. -/
-- Proof sketch: compute the third directional derivative of `x ↦ -log (β - f x)` and rewrite it
-- in terms of the Hessian quadratic form and gradient pairing of `f`. Use the self-concordance
-- inequality for `f`, the quadratic-form lower bound from the previous clause applied to the
-- pointwise Hessian-positivity owner furnished by `hself.hessian_isPositive hx`, and the estimate
-- `β - f x ≤ β - f*` coming from the lower bound hypothesis to obtain the stated constant; when
-- `β ≤ f*`, the strict sublevel domain is empty, so the same statement remains valid without a
-- separate positivity hypothesis on `β - f*`.
theorem sublevelLogBarrier_isSelfConcordantOnWith
    (hself : IsSelfConcordantOnWith dom Mf f) (β fStar : ℝ)
    (h_lower : ∀ ⦃x : E⦄, x ∈ dom → fStar ≤ f x) :
    IsSelfConcordantOnWith
      {x : E | x ∈ dom ∧ f x < β}
      (NNReal.sqrt (1 + Mf ^ (2 : ℕ) * Real.toNNReal (β - fStar)))
      (sublevelLogBarrier f β) :=
  IsSelfConcordantOnWith.iff_canonical.mpr
    ((IsSelfConcordantOnWith.iff_canonical.mp hself).sublevelLogBarrier β fStar h_lower)
