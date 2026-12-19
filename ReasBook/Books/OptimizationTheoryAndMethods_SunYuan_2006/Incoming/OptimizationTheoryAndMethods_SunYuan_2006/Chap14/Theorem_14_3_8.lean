/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_8
import Mathlib.Tactic.Recall

noncomputable section
open Filter Metric
open scoped Matrix
section
variable {n : ℕ}
namespace SpaceDilationMethod
variable (method : _root_.SpaceDilationMethod n)

-- S-118-L86
recall _root_.SpaceDilationMethod.subsequenceGapBound (method : _root_.SpaceDilationMethod n)
    (hRun : method.SatisfiesTheorem1438SourceRun)
    (hHyp : method.SatisfiesTheorem1438Hypotheses) :
    method.HasBoundedScaledObjectiveGapAlongSubsequence

end SpaceDilationMethod
end
end
