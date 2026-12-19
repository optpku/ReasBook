/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Remark_7_2_extra_1
import Mathlib.Tactic.Recall

noncomputable section
open Filter Matrix
open scoped LeastSquares
section
variable {m n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Residual" => EuclideanSpace ℝ (Fin m)

-- S-056-L69
recall _root_.levenbergMarquardtDirection_zero_eq_dampedGaussNewtonFormula (r : Point → Residual) (x : Point)
    (hInv : Invertible (gaussNewtonNormalMatrix r x)) :
    levenbergMarquardtDirection r 0 x =
      -((⅟ (gaussNewtonNormalMatrix r x)).toEuclideanLin (g[r](x)))

-- S-056-L77
recall _root_.solvesGaussNewtonNormalEquation_add_levenbergMarquardtDirection_zero (r : Point → Residual) (x : Point)
    (hInv : Invertible (gaussNewtonNormalMatrix r x)) :
    solvesGaussNewtonNormalEquation r x (x + levenbergMarquardtDirection r 0 x)

-- S-056-L193
recall _root_.dampedGaussNewtonObjective_descends (r : Point → Residual) (x : ℕ → Point) (α : ℕ → ℝ)
    (β ρ τ : ℝ) (mIndex : ℕ → ℕ)
    (run : IsDampedGaussNewtonArmijoSequence r x α β ρ τ mIndex) :
    ∀ k : ℕ, nonlinearLeastSquaresObjective r (x (k + 1)) ≤
      nonlinearLeastSquaresObjective r (x k)

end
end
