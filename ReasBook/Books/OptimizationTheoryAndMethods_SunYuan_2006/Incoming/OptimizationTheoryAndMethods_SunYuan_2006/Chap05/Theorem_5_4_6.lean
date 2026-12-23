/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_6
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix.Norms.L2Operator
section Chapter05Theorem546
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-045-L126
recall _root_.quasiNewton_superlinear_iff_hessianSecantErrorRatio_tendsto_zero {D : Set Point}
    (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (B : ℕ → MatrixN)
    (x : ℕ → Point)
    (hB_posDef : ∀ k : ℕ, (B k).PosDef)
    (h_update :
      ∀ k : ℕ, x (k + 1) = x k - Matrix.toEuclideanLin ((B k)⁻¹) (gradient f (x k)))
    (hx : Tendsto x atTop (nhds h.xStar)) :
    HasQSuperlinearConvergenceTo x h.xStar ↔
      Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar B x) atTop (nhds 0)

end Chapter05Theorem546
end
