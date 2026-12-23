/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter05Theorem544
variable {n : ℕ}

-- S-044-L159
recall _root_.quasiNewton_superlinear_of_secantErrorRatio_tendsto_zero {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_stepsizes : Tendsto A.α atTop (nhds 1)) :
    HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0

-- S-044-L172
recall _root_.quasiNewton_zero_iff_stepsizes_tendsto_one {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secant : HasDenominatorSafeSecantCondition F h.xStar A) :
    (HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0) ↔
      Tendsto A.α atTop (nhds 1)

end Chapter05Theorem544
end
