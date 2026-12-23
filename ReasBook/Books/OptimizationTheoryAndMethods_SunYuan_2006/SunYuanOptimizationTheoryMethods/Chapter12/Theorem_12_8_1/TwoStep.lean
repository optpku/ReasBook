/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_3_extra_1

noncomputable section

open Filter Asymptotics

section

variable {Step : Type*} [AddGroup Step]

/-- The two-step displacement `x_(k + 2) - x_k` used in the reduced-Hessian convergence claim
`(12.8.28)`, viewed as the step fed to `HasSuperlinearlyConvergentStep`. -/
def twoStepDisplacement
    (x : ℕ → Step) : ℕ → Step :=
  fun k ↦ x (k + 2) - x k

/-- Unfolding `twoStepDisplacement x k` gives the source two-step increment `x_(k + 2) - x_k`.
-/
@[simp] theorem twoStepDisplacement_apply
    (x : ℕ → Step) (k : ℕ) :
    twoStepDisplacement x k = x (k + 2) - x k :=
  rfl

end

section

variable {Point : Type*} [NormedAddCommGroup Point]

/-- Helper for Chapter12 Theorem 12.8.1: along the even subsequence, the two-step displacement
is exactly the one-step update from `x (2 * k)` to `x (2 * (k + 1))`. -/
@[simp] theorem twoStepDisplacement_evenSubsequence_apply
    (x : ℕ → Point) (k : ℕ) :
    twoStepDisplacement x (2 * k) = x (2 * (k + 1)) - x (2 * k) := by
  simp [twoStepDisplacement_apply, two_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

namespace HasSuperlinearlyConvergentStep

/-- The even subsequence of a 2-step `Q`-superlinearly convergent reduced-Hessian sequence
converges `Q`-superlinearly in the canonical Chapter 1 sense. This is a bridge/view result:
the source-facing owner remains `HasSuperlinearlyConvergentStep x (twoStepDisplacement x) xStar`.
-/
theorem evenSubsequence_hasQSuperlinearConvergenceTo
    {x : ℕ → Point} {xStar : Point}
    (hx : Tendsto x atTop (nhds xStar))
    (h : HasSuperlinearlyConvergentStep x (twoStepDisplacement x) xStar) :
    HasQSuperlinearConvergenceTo (fun k ↦ x (2 * k)) xStar := by
  let evenIndex : ℕ → ℕ := fun k ↦ 2 * k
  let evenSubsequence : ℕ → Point := x ∘ evenIndex
  let evenStep : ℕ → Point := twoStepDisplacement x ∘ evenIndex
  have hEvenMono : StrictMono evenIndex := by
    intro a b hab
    simpa [evenIndex, two_mul] using Nat.add_lt_add hab hab
  have hEvenTendsto : Tendsto evenIndex atTop atTop :=
    hEvenMono.tendsto_atTop
  have hEvenSubsequenceTendsto : Tendsto evenSubsequence atTop (nhds xStar) := by
    simpa [evenSubsequence] using hx.comp hEvenTendsto
  have hEvenStepSuperlinear :
      HasSuperlinearlyConvergentStep evenSubsequence evenStep xStar := by
    have hRatioEq :
        sqpStepErrorRatio evenSubsequence evenStep xStar =
          sqpStepErrorRatio x (twoStepDisplacement x) xStar ∘ evenIndex := by
      funext k
      simp [evenSubsequence, evenStep, evenIndex, sqpStepErrorRatio]
    refine Tendsto.congr' ?_ (h.comp hEvenTendsto)
    exact Filter.EventuallyEq.of_eq hRatioEq
  have hEvenUpdate :
      ∀ᶠ k in atTop, evenSubsequence (k + 1) = evenSubsequence k + evenStep k := by
    refine Filter.Eventually.of_forall fun k ↦ by
      have hIndex : 2 * (k + 1) = 2 + 2 * k := by omega
      simp [evenSubsequence, evenStep, evenIndex, twoStepDisplacement_apply, sub_eq_add_neg,
        add_comm, hIndex]
  exact hEvenStepSuperlinear.toHasQSuperlinearConvergenceTo hEvenSubsequenceTendsto hEvenUpdate

end HasSuperlinearlyConvergentStep

end
