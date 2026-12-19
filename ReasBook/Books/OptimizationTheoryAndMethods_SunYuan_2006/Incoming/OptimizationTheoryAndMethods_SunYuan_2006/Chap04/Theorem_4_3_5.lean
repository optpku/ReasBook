/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_5
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
variable {n : ℕ}
local notation "Point" => ConjugateGradientPoint n

-- S-024-L36
recall _root_.fletcherReevesConjugateGradient_liminf_gradientNorm_eq_zero (f : Point → ℝ) (hC2 : ContDiff ℝ 2 f)
    (method : ConjugateGradientRun Point f)
    (hFletcherReeves : ConjugateGradientRun.FletcherReeves f method)
    (hWolfe : ConjugateGradientRun.StrongWolfePowell f method)
    (hLevelSetBounded : Bornology.IsBounded (lowerLevelSetOn Set.univ f method.x0)) :
    liminf (fun k : ℕ ↦ ‖gradient f (method.x k)‖) atTop = 0

end
end
