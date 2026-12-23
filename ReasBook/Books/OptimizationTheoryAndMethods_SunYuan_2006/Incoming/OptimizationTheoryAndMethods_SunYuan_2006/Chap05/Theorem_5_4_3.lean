/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import ReasLib.Analysis.Normed.Operator.LowerBound
import ReasLib.Analysis.Convergence.QStep
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_1
import Mathlib.Analysis.Asymptotics.Lemmas
import ReasLib.Optimization.QuasiNewton.Superlinear

open Filter

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_4_3.lean
A convergent quasi-Newton run with invertible approximations and iterates in the domain
converges Q-superlinearly to the selected zero exactly when the secant-error ratio (5.4.4)
tends to zero.
-/
#check (_root_.quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (B : ℕ → (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : ℕ → (EuclideanSpace ℝ (Fin n)))
    (hB_invertible : ∀ k : ℕ, (B k).IsInvertible)
    (h_update : ∀ k : ℕ, x (k + 1) = x k - (B k).inverse (F (x k)))
    (h_iterates_mem : ∀ k : ℕ, x k ∈ D)
    (hx : Tendsto x atTop (nhds hF.xStar)),
    HasQSuperlinearConvergenceTo x hF.xStar ↔
      Tendsto (quasiNewtonSecantErrorRatio F hF.xStar B x) atTop (nhds 0))

/- Equation (5.4.4) defines the normalized secant error. -/
#check (_root_.quasiNewtonSecantErrorRatio :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (xStar : E) (B : ℕ → E →L[ℝ] E) (x : ℕ → E), ℕ → ℝ)

#check (_root_.quasiNewtonSecantErrorRatio_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E)
    (xStar : E)
    (B : ℕ → E →L[ℝ] E)
    (x : ℕ → E)
    (k : ℕ),
    quasiNewtonSecantErrorRatio F xStar B x k =
      ‖(B k - fderiv ℝ F xStar) (x (k + 1) - x k)‖ / ‖x (k + 1) - x k‖)

#check (_root_.linearizationRemainder_le_errorControl :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {u v : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ D)
    (hv : v ∈ D),
    ‖F u - F v - (fderiv ℝ F hF.xStar) (u - v)‖ ≤
      max hF.gamma 0 * (‖u - hF.xStar‖ + 2 * ‖v - hF.xStar‖) * ‖u - v‖)
