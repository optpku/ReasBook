/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_4_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_3
import Mathlib.Analysis.SpecificLimits.Basic
import ReasLib.Optimization.QuasiNewton.SmallStart
import ReasLib.Analysis.Convergence.RRate
import ReasLib.Analysis.Series.Dissipation
import ReasLib.Optimization.QuasiNewton.Superlinear

open Filter

/- A sequence with a global geometric bound on its norm errors converges to its reference
point and has summable norm errors. -/
#check (_root_.linearlyConvergesTo_tendsto_and_summableErrorNorm :
  ∀ {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hlinear : LinearlyConvergesTo x xStar),
    Tendsto x atTop (nhds xStar) ∧ Summable (fun k ↦ ‖x k - xStar‖))

/- A nonnegative real sequence with summable nonnegative additive forcing tends to zero if
some subsequence does. The strictly monotone extraction and its limit are exactly the
witnesses of the source premise `HasSubsequenceTendstoTo a 0`. -/
#check (_root_.ADMM.ConvergenceProof.energy_tendsto_zero_of_subsequence :
  ∀ {a v : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hv_nonneg : ∀ n, 0 ≤ v n)
    (hv_sum : Summable v)
    (hrec : ∀ n, a (n + 1) ≤ a n + v n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ),
    Tendsto (a ∘ φ) atTop (nhds 0) → Tendsto a atTop (nhds 0))

/- A nonnegative real sequence subject to affine one-step control by independently summable
nonnegative multiplicative and additive errors tends to zero if a subsequence tends to zero. -/
#check (_root_.Real.tendsto_zero_of_subsequence_of_summable_affine_error :
  ∀ {a u v : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hu_nonneg : ∀ n, 0 ≤ u n)
    (hv_nonneg : ∀ n, 0 ≤ v n)
    (hrec : ∀ n, a (n + 1) ≤ (1 + u n) * a n + v n)
    (hu_sum : Summable u)
    (hv_sum : Summable v)
    (hsub : HasSubsequenceTendstoTo a 0),
    Tendsto a atTop (nhds 0))

/- The quasi-Newton secant-error ratio is bounded by the operator norm of the Jacobian
approximation error at each index, including when the step is zero.
The source estimate is the specialization to the sequences `A.B` and `A.x` of a
Jacobian quasi-Newton trajectory, at the selected zero `hF.xStar`. -/
#check (_root_.quasiNewtonSecantErrorRatio_le_opNorm_error :
  ∀ {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar : EuclideanSpace ℝ (Fin n)) (B : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ),
    quasiNewtonSecantErrorRatio F xStar B x k ≤ ‖B k - fderiv ℝ F xStar‖)

/- For a linearly convergent Jacobian quasi-Newton trajectory under either the additive or
the σ-controlled update bound, a subsequence of Jacobian approximation errors tending to
zero forces the whole error norm sequence to tend to zero. -/
#check (_root_.QuasiNewton.jacobianErrorNorm_tendsto_zero_of_subsequence :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
      ∃ α1 α2,
        SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2)
    {x0 : EuclideanSpace ℝ (Fin n)}
    {B0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (A : JacobianQuasiNewtonIteration D F domU U x0 B0)
    (hlinear : LinearlyConvergesTo A.x hF.xStar)
    (h_vanishing :
      HasSubsequenceTendstoTo (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) 0),
    Tendsto (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) atTop (nhds 0))

/- Under either the additive or the σ-controlled update bound and the fixed-start linear
convergence guarantee, a Jacobian quasi-Newton trajectory whose Jacobian approximation
errors have a subsequence tending to zero converges Q-superlinearly to `hF.xStar`. -/
#check (_root_.JacobianQuasiNewtonSmallStartConvergence.qSuperlinear_of_jacobianErrorSubseq :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
      ∃ α1 α2,
        SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2)
    {x0 : EuclideanSpace ℝ (Fin n)}
    {B0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hsmall :
      JacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 B0)
    (A : JacobianQuasiNewtonIteration D F domU U x0 B0)
    (h_vanishing :
      HasSubsequenceTendstoTo (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) 0),
    HasQSuperlinearConvergenceTo A.x hF.xStar)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Corollary_5_4_11.lean
Chapter05 Corollary 5.4.11. Under the local quasi-Newton assumptions and either the additive or the σ-controlled
Jacobian update bound, there are positive starting radii around the selected zero and its
derivative. Every initial pair within these radii admits a trajectory and all such
trajectories converge linearly. Any such trajectory whose Jacobian approximation errors
have a subsequence tending to zero converges Q-superlinearly to the selected zero. -/
#check (_root_.QuasiNewton.smallStart_qSuperlinear_of_jacobianErrorSubseq :
  ∀ {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
      ∃ α1 α2,
        SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2),
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      ‖x0 - hF.xStar‖ < ε →
      ‖B0 - fderiv ℝ F hF.xStar‖ < δ →
      JacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 B0 ∧
        ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0,
          HasSubsequenceTendstoTo (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) 0 →
            HasQSuperlinearConvergenceTo A.x hF.xStar)
