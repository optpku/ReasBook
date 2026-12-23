/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_4_3
import Mathlib.Tactic.Recall

noncomputable section
open Filter Matrix LinearMap
open scoped Matrix.Norms.L2Operator
section
variable {m n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

-- S-060-L126
recall _root_.moreLevenbergMarquardt_liminf_scaledGradient_eq_zero_of_sigma_le_half (r : Point → ResidualVector) (hC1 : ContDiff ℝ 1 r)
    (run : MoreLevenbergMarquardtSequence r) (hσ : run.sigma ≤ 1 / 2) :
    liminf (fun k : ℕ ↦ ‖moreLevenbergMarquardtScaledGradient run k‖) atTop = 0

-- S-060-L141
recall _root_.moreLevenbergMarquardt_liminf_normalGradient_eq_zero_of_sigma_le_half (r : Point → ResidualVector)
    (hC1 : ContDiff ℝ 1 r)
    (run : MoreLevenbergMarquardtSequence r)
    (hσ : run.sigma ≤ 1 / 2)
    (hJacobianBounded : Bornology.IsBounded (Set.range (moreLevenbergMarquardtJacobian run))) :
    liminf
        (fun k : ℕ ↦
          ‖Matrix.toEuclideanLin ((moreLevenbergMarquardtJacobian run k)ᵀ) (r (run.x k))‖)
        atTop = 0

end
end

noncomputable section
open Filter Matrix LinearMap
open scoped Matrix.Norms.L2Operator
section
variable {m n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ
namespace MoreLevenbergMarquardtSequence

-- S-060-L159
recall _root_.MoreLevenbergMarquardtSequence.tendsto_normalGradientNorm_zero_of_uniformContinuous_fderiv (r : Point → ResidualVector)
    (hC1 : ContDiff ℝ 1 r)
    (run : MoreLevenbergMarquardtSequence r)
    (hσ : run.sigma ≤ 1 / 2)
    (hJacobianBounded : Bornology.IsBounded (Set.range (moreLevenbergMarquardtJacobian run)))
    (hu : UniformContinuous (fderiv ℝ r)) :
    Tendsto
      (fun k : ℕ ↦
        ‖Matrix.toEuclideanLin ((moreLevenbergMarquardtJacobian run k)ᵀ) (r (run.x k))‖)
      atTop
      (nhds 0)

end MoreLevenbergMarquardtSequence
end
end
