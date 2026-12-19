/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_2
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_3_3
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_3_3.ActiveProjection

noncomputable section

open Filter

section Chapter12Corollary1234

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
local notation "∇" => @gradient ℝ Point _ _ _ _

namespace HasSuperlinearlyConvergentStep

private def activePart
    (problem : StandardPenaltyProblem n m)
    (xStar : Point)
    (μ : Multiplier) : Multiplier :=
  let _ :
      DecidablePred (fun i : Fin m ↦ i ∈ problem.activeConstraintSet xStar) :=
    Classical.decPred _
  ∑ i : Fin m,
    EuclideanSpace.single i
      (if i ∈ problem.activeConstraintSet xStar then μ i else 0)

/-- Helper for Chapter12 Corollary 12.3.4: the raw Hessian-model defect `(B k - W*) (d k)`. -/
private def rawModelDefectLocal
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ) : Point :=
  (B k - problem.lagrangianHessianAt h1231.xStar h1231.lamStar) (d k)

/-- Helper for Chapter12 Corollary 12.3.4: the exact projection complement of the raw
Hessian-model defect. -/
def modelProjectionComplementLocal
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (k : ℕ) : Point :=
  rawModelDefectLocal problem x d B h1231 k -
    problem.activeConstraintNullspaceProjection (x k) h1231.xStar
      (rawModelDefectLocal problem x d B h1231 k)

/-- Helper for Chapter12 Corollary 12.3.4: the projection complement is exactly the current
active-Jacobian image minus its image-to-complement gap. -/
lemma modelProjectionComplement_eq_currentActiveJacobianImage_sub_gapLocal
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    :
    (fun k ↦ modelProjectionComplementLocal problem x d B h1231 k) =
      (fun k ↦
        problem.activeConstraintJacobian (x k) h1231.xStar
            (activePart problem h1231.xStar (lam k - h1231.lamStar)) -
          (problem.activeConstraintJacobian (x k) h1231.xStar
              (activePart problem h1231.xStar (lam k - h1231.lamStar)) -
            modelProjectionComplementLocal problem x d B h1231 k)) := by
  -- Expand the theorem-local gap surface and cancel the duplicated current-image term.
  funext k
  abel_nf

/-- Helper for Chapter12 Corollary 12.3.4: the current active-Jacobian image is exactly the sum
of its image-to-complement gap and the model projection complement. -/
lemma currentActiveJacobianImage_eq_gap_add_modelProjectionComplementLocal
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    :
    (fun k ↦
      problem.activeConstraintJacobian (x k) h1231.xStar
          (activePart problem h1231.xStar (lam k - h1231.lamStar))) =
      (fun k ↦
        (problem.activeConstraintJacobian (x k) h1231.xStar
              (activePart problem h1231.xStar (lam k - h1231.lamStar)) -
            modelProjectionComplementLocal problem x d B h1231 k) +
          modelProjectionComplementLocal problem x d B h1231 k) := by
  -- Expand the same gap surface in the additive direction needed by `IsBigO.add`.
  funext k
  abel_nf

end HasSuperlinearlyConvergentStep

end Chapter12Corollary1234
