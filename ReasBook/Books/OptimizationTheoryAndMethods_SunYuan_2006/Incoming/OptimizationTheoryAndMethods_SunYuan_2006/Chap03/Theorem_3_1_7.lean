/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import Mathlib.Tactic.Recall

open Filter
noncomputable section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
variable {f : (EuclideanSpace ℝ (Fin n)) → ℝ} {xStar : (EuclideanSpace ℝ (Fin n))} {x : ℕ → (EuclideanSpace ℝ (Fin n))} {α : ℕ → ℝ}

-- S-007-L946
#check @_root_.gradient_gap_ratio_liminf_ge_two_mul_lambda_min
example (x : ℕ → Point)
    (α : ℕ → ℝ)
    {m lambdaMin lambdaMax : ℝ}
    (hC2 : ∃ s ∈ nhds xStar, ContDiffOn ℝ 2 f s)
    (hStationary : IsStationaryPoint f xStar)
    (hLambdaMin :
      IsLeast
        {μ : ℝ | Module.End.HasEigenvalue (hessianAt f xStar).toLinearMap μ}
        lambdaMin)
    (hLambdaMax :
      IsGreatest
        {μ : ℝ | Module.End.HasEigenvalue (hessianAt f xStar).toLinearMap μ}
        lambdaMax)
    (hm : 0 < m)
    (hmMin : m ≤ lambdaMin)
    (hSeq : IsSteepestDescentSequence f x α)
    (hx : Tendsto x atTop (nhds xStar))
    (hGapNe : ∀ k : ℕ, f (x k) ≠ f xStar) :
    2 * lambdaMin ≤
      Filter.liminf
        (fun k ↦ ‖gradient f (x k)‖ ^ (2 : ℕ) / (f (x k) - f xStar))
        atTop := by
  apply _root_.gradient_gap_ratio_liminf_ge_two_mul_lambda_min <;> assumption

end
