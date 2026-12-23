/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_5_4
import Mathlib.Tactic.Recall

-- The four alternatives characterize a solution via the existence of a pair.
-- See the paragraph after Lemma 13.5.4 on page 584.

open Matrix
noncomputable section
section
variable {m n : ℕ}
variable {B : MatrixN n} {g d : StepVector n} {A : JacobianMatrix n m}
  {c : ConstraintVector m} {Δ ξ t u : ℝ}

-- S-104-L101
recall _root_.isCdtSolution_iff_exists_multiplierStep_and_case (hq : IsCdtConstraintQualified Δ ξ c A) (hB : B.PosDef) :
    IsCdtSolution B g A c Δ ξ d ↔
      d ∈ cdtFeasibleSet Δ ξ c A ∧
        ∃ t u : ℝ, d = cdtMultiplierStep B g A c t u ∧ IsCdtMultiplierCase A c Δ ξ d t u

#check @cdtMultiplierStep_isCdtSolution_of_feasible_and_case
#check @isCdtOptimalityPair_iff_step_and_case

end
end
