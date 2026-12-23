/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_16
import ReasLib.Optimization.Algorithms.CubicNewton.EstimatingSequence

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_14.lean
Definition 4.2.14 packages a cubic Newton estimating sequence for `f` centered at `x0`.
The affine models `ℓ_k` allow constant terms in the initialization and affine-gradient
updates. Cubic regularization with parameter `C / 2` gives the common penalty
`(C / 6) ‖y - x0‖^3` in `ψ_k(y)`. Each `x_k` globally minimizes `ψ_k`, and the
scales and increments satisfy `A_{k+1} = A_k + a_k`. The relation `𝓡_k^1` bounds
`A_k f(x_k)` by the minimum `ψ_k(x_k) = ψ_k^*`; `𝓡_k^2` bounds `ψ_k(y)` above
by `A_k f(y) + ((2 * L3 + C) / 6) ‖y - x0‖^3`.

This cubic-specific bundle refines the generic estimating-sequence viewpoint of
Chapter 2. The accelerated and optimal cubic Newton schemes similarly use estimating
functions with minimizing points. Chapter 3's sampled affine minorant also uses affine
maps to include the constant term. -/
#check (@_root_.CubicNewton.EstimatingSequence :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (E → ℝ) → E → ℝ → ℝ → Type u)

/-- The cubic estimating functions built from a sequence of affine parts `ℓ_k`, a base point `x0`,
and a cubic regularization parameter `C`. This is the stagewise cubic regularization owner from
Definition 4.2.16 applied to the affine parts `ℓ_k`, with parameter `C / 2` so that the penalty
term is `(C / 6) ‖x - x0‖^3`. -/
abbrev cubicNewtonEstimatingFunction
    (affinePart : ℕ → E →ᵃ[ℝ] ℝ) (C : ℝ) (x0 : E) :
    ℕ → E → ℝ :=
  CubicNewton.estimatingFunction affinePart C x0

/-- Evaluating the cubic-Newton estimating function at stage `k` recovers
`ℓ_k(x) + (C / 6) ‖x - x0‖^3`. -/
@[simp] theorem cubicNewtonEstimatingFunction_apply
    (affinePart : ℕ → E →ᵃ[ℝ] ℝ) (C : ℝ) (x0 : E) (k : ℕ) (x : E) :
    cubicNewtonEstimatingFunction affinePart C x0 k x =
      affinePart k x + (C / 6) * ‖x - x0‖ ^ (3 : ℕ) :=
  CubicNewton.estimatingFunction_apply affinePart C x0 k x

end
