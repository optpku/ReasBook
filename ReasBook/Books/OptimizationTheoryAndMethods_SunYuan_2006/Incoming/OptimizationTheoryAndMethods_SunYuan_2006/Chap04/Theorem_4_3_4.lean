/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_4.Inexact
import Mathlib.Tactic.Recall

open scoped BigOperators
noncomputable section
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ}
open ConjugateGradientRun

-- S-023-L201
recall _root_.fletcherReeves_directionRatio_bounds (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    -(Finset.sum (Finset.range (k + 1)) fun j ↦ hWolfe.σ ^ j) ≤
      method.toConjugateGradientRun.directionRatio k ∧
      method.toConjugateGradientRun.directionRatio k ≤
        -2 + Finset.sum (Finset.range (k + 1)) (fun j ↦ hWolfe.σ ^ j)

-- S-023-L230
recall _root_.fletcherReeves_descentDirection (method : FletcherReevesMethod E f)
    (hWolfe : StrongWolfePowell f method.toConjugateGradientRun)
    (k : ℕ)
    (hk : ¬ method.terminatedAt k) :
    IsDescentDirectionAt f (method.x k) (method.d k)

end
end

-- A strong Wolfe search need not find an exact ray minimum. These
-- versions apply to the actual inexact recurrence in the book.
#check @ConjugateGradientRun.fletcherReeves_directionRatio_bounds
#check @ConjugateGradientRun.FletcherReeves.descentDirection
