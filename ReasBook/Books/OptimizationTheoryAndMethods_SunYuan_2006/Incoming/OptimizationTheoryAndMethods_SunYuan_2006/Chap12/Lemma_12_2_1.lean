/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Topology
section
variable {n m : ℕ}
namespace StandardPenaltyProblem

-- S-088-L174
recall _root_.StandardPenaltyProblem.mem_wilsonHanPowellSubproblem_iff (problem : StandardPenaltyProblem n m)
    (c : EuclideanSpace ℝ (Fin m))
    (g : EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    d.ofLp ∈ problem.wilsonHanPowellSubproblem c g A B ↔
      linearizedConstraintValue c A d ∈ problem.feasibleConstraintSet

end StandardPenaltyProblem
end
end

noncomputable section
open Filter
open scoped Topology
section
variable {n m : ℕ}

-- S-088-L266
recall _root_.sqpPenalty_hasOneSidedDirectionalDerivAt_of_satisfiesKKT (problem : StandardPenaltyProblem n m)
    (σ : ℝ)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_objective :
      HasLineDerivAt ℝ problem.objective (dotProduct gk dk) xk dk)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk) :
    HasOneSidedDirectionalDerivAt
      (problem.l1ExactPenalty σ)
      (oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk)
      xk
      dk

-- S-088-L288
recall _root_.sqpPenaltyRightDeriv_le_of_satisfiesKKT (problem : StandardPenaltyProblem n m)
    (σ : ℝ)
    (hσ_nonneg : 0 ≤ σ)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_objective :
      HasLineDerivAt ℝ problem.objective (dotProduct gk dk) xk dk)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk) :
    oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) xk dk ≤
      -dotProduct dk (Matrix.toEuclideanLin Bk dk)
        - σ * (c⁽-⁾[problem] xk).l1Norm
        + dotProduct lamk (problem.constraintMap xk)

-- S-088-L307
recall _root_.isOneSidedDescentDirection_sqpL1Penalty_of_satisfiesKKT (problem : StandardPenaltyProblem n m)
    (σ : ℝ)
    (xk dk gk : EuclideanSpace ℝ (Fin n))
    (Bk : Matrix (Fin n) (Fin n) ℝ)
    (Ak : Matrix (Fin n) (Fin m) ℝ)
    (lamk : EuclideanSpace ℝ (Fin m))
    (h_objective :
      HasLineDerivAt ℝ problem.objective (dotProduct gk dk) xk dk)
    (h_constraint :
      ∀ i : Fin m,
        HasLineDerivAt ℝ (problem.constraint i) ((Matrix.toEuclideanLin Ak.transpose dk) i) xk dk)
    (h_kkt : problem.SatisfiesKKT (problem.constraintMap xk) gk Ak Bk dk lamk)
    (h_curvature : 0 < dotProduct dk (Matrix.toEuclideanLin Bk dk))
    (hσ : ‖lamk‖∞ ≤ σ) :
    IsOneSidedDescentDirection (problem.l1ExactPenalty σ) xk dk

end
end
