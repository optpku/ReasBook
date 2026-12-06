/-
Authors: Yankun Wang
-/

module

import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

open Finset Real

/-- Remark 9.8.1: for `2 ≤ m`, the reciprocal `1/m` is the telescoping product
`(m - 1)/m · (m - 2)/(m - 1) ··· 2/3 · 1/2`, that is,
`∏ j ∈ Finset.Ico 2 (m + 1), (1 - 1 / (j : ℚ))`. -/
public theorem inv_eq_prod_one_sub_inv (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) / m = Finset.prod (Finset.Ico 2 (m + 1)) (fun j ↦ 1 - 1 / (j : ℚ)) :=
  sorry

/-- The fraction-chain form of `inv_eq_prod_one_sub_inv`: `1/m` equals the
telescoping product `∏ j ∈ Finset.Ico 2 (m + 1), (j : ℚ) / (j - 1)`. -/
public theorem inv_eq_prod_div (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) / m =
      Finset.prod (Finset.Ico 2 (m + 1)) (fun j ↦ ((j - 1 : ℕ) : ℚ) / (j : ℚ)) :=
  sorry

/-- Additive form of the telescoping product: for `1 ≤ m`, the logarithm of `1/m`
is the sum of the logarithms `Real.log (1 - 1 / (j : ℝ))` over `j` in
`Finset.Ico 2 (m + 1)`; for `m = 1` both sides are empty. -/
public theorem log_inv_eq_sum_log_one_sub_inv (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((1 : ℝ) / m) = ∑ j ∈ Finset.Ico 2 (m + 1), Real.log (1 - 1 / (j : ℝ)) :=
  sorry
