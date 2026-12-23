/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Finset.Max
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_4_1

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {ambientDim constraintDim tangentDim : ℕ}

namespace AdaptivePenaltyNullSpaceMethod

/-- The source denominator `M_k = max_{1 ≤ i ≤ k} ‖B_i‖₂ + 1` from `(13.4.41)`, encoded on
book indices `k = 1, 2, 3, ...` by taking the supremum over `Finset.Icc 0 k` and assigning the
dummy index `0` the value `0`. -/
def hessianNormEnvelope
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (k : ℕ) : ℝ :=
  (Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
      (fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂) + 1

/-- Unfolding `method.hessianNormEnvelope k` gives the source denominator `(13.4.41)`. -/
theorem hessianNormEnvelope_eq
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (k : ℕ) :
    method.hessianNormEnvelope k =
      (Finset.Icc 0 k).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le k))
          (fun i ↦ if i = 0 then 0 else ‖method.hessianApproximation i‖₂) + 1 :=
  rfl

#print axioms AdaptivePenaltyNullSpaceMethod.hessianNormEnvelope

end AdaptivePenaltyNullSpaceMethod
