/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Residual

/-! # The scalar recurrence is the exact solution of every trust-region subproblem -/

open Filter Matrix
open scoped LeastSquares Topology RealInnerProductSpace

noncomputable section

namespace HolderLM

abbrev P (x : ℝ) := leastSquaresTrustRegionSubproblem (J (lift x)) (r (lift x)) 2 (by norm_num)

@[simp] theorem coord (x : ℝ) : lift x 0 = x := rfl
@[simp] theorem r₀ (x : V) : r x 0 = x 0 := rfl
@[simp] theorem r₁ (x : V) : r x 1 = h (x 0) := rfl

theorem grad (x : ℝ) : (P x).gradient 0 = x-u x*h x := by
  simp [P, leastSquaresTrustRegionSubproblem, trustRegionLevenbergMarquardtGradient,
    toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, jac, sub_eq_add_neg]

theorem hess (x : ℝ) : (P x).hessianApprox 0 0 = 1+u x^2 := by
  simp [P, leastSquaresTrustRegionSubproblem, Matrix.mul_apply, Fin.sum_univ_two, jac, sq]

def step (x : ℝ) := lift (nextX x - x)

theorem update (x : ℝ) : lift x + step x = lift (nextX x) := by
  ext i
  fin_cases i
  simp [step]

theorem quad (x : ℝ) (d : V) :
    (P x).quadraticModel d = (P x).fAtCenter + (x-u x*h x)*d 0 +
      1/2*(1+u x^2)*(d 0)^2 := by
  rw [TrustRegionSubproblem.quadraticModel]
  simp [dotProduct,mulVec,grad,hess]
  ring

theorem diff (x : ℝ) (d : V) :
    (P x).quadraticModel d - (P x).quadraticModel (step x) =
      1/2*(1+u x^2)*(d 0-(nextX x-x))^2 := by
  rw [quad,quad,step,coord]
  linear_combination (d 0-(nextX x-x)) * normal x

theorem pred (x : ℝ) : (P x).predictedReduction (step x) =
    1/2*(1+u x^2)*(nextX x-x)^2 := by
  rw [TrustRegionSubproblem.predictedReduction,diff]
  simp only [PiLp.zero_apply, zero_sub, neg_sq]

namespace Small

variable {x : ℝ} (a : Small x)

include a

theorem grad_ne : (P x).gradient ≠ 0 := by
  intro hz
  have ht := grad x
  rw [hz] at ht
  change (0:ℝ) = _ at ht
  have hn := normal x
  rw [← ht, zero_add] at hn
  exact (ne_of_lt (show nextX x-x < 0 by linarith only [a.shrink,a.pos]))
    ((mul_eq_zero.mp hn).resolve_left (by positivity))

theorem interior : ‖step x‖ < 2 := by
  rw [step,lift_norm,abs_lt]
  constructor <;> linarith only [a.next.pos, a.shrink, a.pos, a.le]

theorem exact_step : (P x).IsSolution (step x) := by
  constructor
  · rw [TrustRegionSubproblem.feasibleSet, Metric.mem_closedBall, dist_zero_right]
    exact a.interior.le
  · intro d _
    change (P x).quadraticModel (step x) ≤ (P x).quadraticModel d
    apply sub_nonneg.mp
    rw [diff]
    positivity

theorem approx : (P x).isApproximateSolution 1 (step x) := by
  refine ⟨a.exact_step.1, Or.inl ?_⟩
  rw [TrustRegionSubproblem.hasCauchyModelUpperBound]
  exact a.exact_step.2 (P x).cauchyPoint_isCauchyPointOnGradientRay.1.1

theorem ratio : (1:ℝ)/4 ≤ (P x).reductionRatio (lift x) f (step x) := by
  rw [TrustRegionSubproblem.reductionRatio, TrustRegionSubproblem.actualReduction,
    HolderLM.pred, update, feq, feq, coord, coord]
  exact (le_div_iff₀ a.pred.1).mpr a.accept

end Small

end HolderLM
