/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EnclosingBall
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open scoped BigOperators

namespace FourPointEnclosingBall

/-- The planar point with coordinates `(x, y)` used in Exercise 9.6. -/
def point (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

/-- The first coordinate of `point x y` is `x`. -/
@[simp] theorem point_apply_zero (x y : ℝ) :
    point x y 0 = x := by
  simp [point]

/-- The second coordinate of `point x y` is `y`. -/
@[simp] theorem point_apply_one (x y : ℝ) :
    point x y 1 = y := by
  simp [point]

/-- The squared norm of `point x y` is `x^2 + y^2`. -/
@[simp] theorem point_norm_sq (x y : ℝ) :
    ‖point x y‖ ^ (2 : ℕ) = x ^ (2 : ℕ) + y ^ (2 : ℕ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  norm_num [point]

/-- The four points in the plane that must be contained in the circle of Exercise 9.6. -/
def points : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![
    point 1 (-4),
    point (-2) (-2),
    point (-4) 1,
    point 4 5
  ]

@[simp] theorem points_zero :
    points 0 = point 1 (-4) :=
  rfl

@[simp] theorem points_one :
    points 1 = point (-2) (-2) :=
  rfl

@[simp] theorem points_two :
    points 2 = point (-4) 1 :=
  rfl

@[simp] theorem points_three :
    points 3 = point 4 5 :=
  rfl

/-- The smallest enclosing circle in Exercise 9.6 has center `(1, 1)` and squared radius
`25`. -/
def primalOptimizer : EnclosingBall.PrimalPoint (EuclideanSpace ℝ (Fin 2)) :=
  { center := point 1 1, radiusSq := 25 }

/-- The optimal center in `primalOptimizer` is `(1, 1)`. -/
@[simp] theorem primalOptimizer_center :
    primalOptimizer.center = point 1 1 :=
  rfl

/-- The optimal squared radius in `primalOptimizer` is `25`. -/
@[simp] theorem primalOptimizer_radiusSq :
    primalOptimizer.radiusSq = 25 :=
  rfl

/-- The named primal optimizer is feasible for the smallest-enclosing-circle problem. -/
@[simp] theorem primalOptimizer_mem_feasibleSet :
    primalOptimizer ∈ EnclosingBall.feasibleSet points := by
  rw [EnclosingBall.mem_feasibleSet]
  intro i
  fin_cases i <;>
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] <;>
    norm_num [points, primalOptimizer,
      point]

/-- The solved dual multiplier vector for Exercise 9.6 is `(1 / 3, 0, 1 / 4, 5 / 12)`. -/
def dualOptimizer : stdSimplex ℝ (Fin 4) :=
  ⟨![(1 / 3 : ℝ), 0, (1 / 4 : ℝ), (5 / 12 : ℝ)], by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]⟩

/-- The coordinates of the solved dual multiplier vector are the source weights
`(1 / 3, 0, 1 / 4, 5 / 12)`. -/
@[simp] theorem dualOptimizer_apply (i : Fin 4) :
    dualOptimizer i =
      ![(1 / 3 : ℝ), 0, (1 / 4 : ℝ), (5 / 12 : ℝ)] i := by
  rfl

/-- The `i`-th coordinate of the dual barycenter is the weighted sum of the `i`-th source-point
coordinates. -/
@[simp] theorem dualBarycenter_apply (l : Fin 4 → ℝ) (i : Fin 2) :
    EnclosingBall.dualBarycenter points l i =
      ∑ j : Fin 4, l j * points j i := by
  change (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i)
    (∑ j : Fin 4, l j • points j) = _
  rw [map_sum]
  simp

/-- The source points have squared norms `17`, `8`, `17`, and `41`. -/
@[simp] theorem points_norm_sq_zero :
    ‖points 0‖ ^ (2 : ℕ) = 17 := by
  norm_num [points, point_norm_sq, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]

@[simp] theorem points_norm_sq_one :
    ‖points 1‖ ^ (2 : ℕ) = 8 := by
  norm_num [points, point_norm_sq, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

@[simp] theorem points_norm_sq_two :
    ‖points 2‖ ^ (2 : ℕ) = 17 := by
  norm_num [points, point_norm_sq, Matrix.cons_val_two,
    Matrix.cons_val_fin_one]

@[simp] theorem points_norm_sq_three :
    ‖points 3‖ ^ (2 : ℕ) = 41 := by
  norm_num [points, point_norm_sq, Matrix.cons_val_three,
    Matrix.cons_val_fin_one]

/-- The primal optimizer center `(1, 1)` has squared norm `2`. -/
@[simp] theorem primalOptimizer_center_norm_sq :
    ‖primalOptimizer.center‖ ^ (2 : ℕ) = 2 := by
  rw [primalOptimizer_center]
  norm_num [point_norm_sq]

/-- The solved dual barycenter agrees with the primal optimizer center `(1, 1)`. -/
@[simp] theorem dualBarycenter_dualOptimizer :
    EnclosingBall.dualBarycenter points dualOptimizer =
      primalOptimizer.center := by
  apply PiLp.ext
  change ∀ i : Fin 2, EnclosingBall.dualBarycenter points dualOptimizer i = primalOptimizer.center i
  rw [Fin.forall_fin_two]
  constructor <;> rw [dualBarycenter_apply, primalOptimizer_center, Fin.sum_univ_four] <;>
    norm_num [dualOptimizer_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_fin_one]

/-- Evaluating the primal objective at `primalOptimizer` gives `25`. -/
@[simp] theorem primalObjective_primalOptimizer :
    EnclosingBall.PrimalPoint.objective primalOptimizer = 25 :=
  rfl

/-- Evaluating the dual objective at `dualOptimizer` gives `25`. -/
@[simp] theorem dualObjective_dualOptimizer :
    EnclosingBall.dualObjective points dualOptimizer = 25 := by
  rw [EnclosingBall.dualObjective_eq, dualBarycenter_dualOptimizer,
    primalOptimizer_center_norm_sq, Fin.sum_univ_four]
  norm_num [dualOptimizer_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_6.lean -/
/-- Chapter09 Exercise 9.6 (1): the smallest-circle problem is formulated as the convex program
minimizing `EnclosingBall.PrimalPoint.objective` over
`EnclosingBall.feasibleSet points`, and the optimizer is the center-radius pair
`primalOptimizer`. -/
theorem primal_isMinOn :
    IsMinOn
      EnclosingBall.PrimalPoint.objective
      (EnclosingBall.feasibleSet points)
      primalOptimizer := by
  rw [isMinOn_iff]
  intro z hz
  -- Compare every feasible primal point with the explicit dual optimizer via weak duality.
  calc
    EnclosingBall.PrimalPoint.objective primalOptimizer = 25 :=
      primalObjective_primalOptimizer
    _ = EnclosingBall.dualObjective points dualOptimizer := by
      symm
      exact dualObjective_dualOptimizer
    _ ≤ z.radiusSq :=
      EnclosingBall.dualObjective_le_radiusSq hz dualOptimizer
    _ = EnclosingBall.PrimalPoint.objective z := by
      rfl

/-- Chapter09 Exercise 9.6 (2): the explicit dual problem is solved by the multiplier vector
`dualOptimizer`. -/
theorem dual_isMaxOn :
    IsMaxOn
      (EnclosingBall.dualObjective points)
      (stdSimplex ℝ (Fin 4))
      dualOptimizer := by
  rw [isMaxOn_iff]
  intro l hl
  -- Compare each feasible multiplier with the primal optimizer via weak duality.
  calc
    EnclosingBall.dualObjective points l ≤
        EnclosingBall.PrimalPoint.objective primalOptimizer := by
      change EnclosingBall.dualObjective points
          (↑(⟨l, hl⟩ : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) ≤
            EnclosingBall.PrimalPoint.objective primalOptimizer
      simpa only [EnclosingBall.PrimalPoint.objective_eq] using
        EnclosingBall.dualObjective_le_radiusSq
          primalOptimizer_mem_feasibleSet
          (⟨l, hl⟩ : stdSimplex ℝ (Fin 4))
    _ = 25 := primalObjective_primalOptimizer
    _ = EnclosingBall.dualObjective points dualOptimizer := by
      symm
      exact dualObjective_dualOptimizer

/-- Chapter09 Exercise 9.6 (3): the optimal value of the primal convex program is `25`, so the
smallest enclosing circle has radius `5`. -/
theorem primal_optimalValue :
    EnclosingBall.PrimalPoint.objective primalOptimizer = 25 :=
  primalObjective_primalOptimizer

/-- Chapter09 Exercise 9.6 (4): the optimal value of the solved dual problem is also `25`. -/
theorem dual_optimalValue :
    EnclosingBall.dualObjective points dualOptimizer = 25 :=
  dualObjective_dualOptimizer

end FourPointEnclosingBall
