/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_6
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}
namespace ConjugateGradientRun.DaiYuan
variable {method : ConjugateGradientRun E f}
local notation "LevelSet" => lowerLevelSetOn Set.univ f method.x0

-- S-025-L95
recall _root_.ConjugateGradientRun.DaiYuan.descentDirection (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    (k : ℕ) (hk : method.g k ≠ 0) :
    IsDescentDirectionAt f (method.x k) (method.d k)

-- S-025-L109
recall _root_.ConjugateGradientRun.DaiYuan.gradientNorm_liminf_zero (hDaiYuan : DaiYuan f method)
    (hStationary : method.HasStationaryContinuation)
    (hC1 : ContDiffOn ℝ 1 f LevelSet)
    (hBddBelow : BddBelow (f '' LevelSet))
    (hGradLipschitz : ∃ L : NNReal, LipschitzOnWith L (gradient f) LevelSet) :
    liminf (fun k : ℕ ↦ ‖gradient f (method.x k)‖) atTop = 0

end ConjugateGradientRun.DaiYuan
end
end
