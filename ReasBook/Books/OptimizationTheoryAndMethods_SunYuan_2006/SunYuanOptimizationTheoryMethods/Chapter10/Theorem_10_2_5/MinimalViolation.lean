/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Algorithm_10_2_3

noncomputable section

section

variable {n m : ℕ}

namespace StandardPenaltyProblem

/-- The minimal violation value of the Chapter 10 constraint norm, encoding the source quantity
`min_x ‖c⁽-⁾(x)‖` as `sInf (Set.range fun x ↦ ‖c⁽-⁾(x)‖)` on `ℝ`. -/
def minimalViolationValue (problem : StandardPenaltyProblem n m) : ℝ :=
  sInf (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ ‖c⁽-⁾[problem] x‖)

/-- The minimizing set for the Chapter 10 violation norm consists of the points where
`‖c⁽-⁾(x)‖ = problem.minimalViolationValue`. -/
def minimalViolationSet (problem : StandardPenaltyProblem n m) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖c⁽-⁾[problem] x‖ = problem.minimalViolationValue}

/-- Membership in `problem.minimalViolationSet` is exactly the equation
`‖c⁽-⁾[problem] x‖ = problem.minimalViolationValue`. -/
theorem mem_minimalViolationSet_iff
    (problem : StandardPenaltyProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.minimalViolationSet ↔
      ‖c⁽-⁾[problem] x‖ = problem.minimalViolationValue :=
  Iff.rfl

/-- The Chapter 10 minimal violation value is bounded above by every attained violation norm. -/
theorem minimalViolationValue_le_constraintViolationNorm
    (problem : StandardPenaltyProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    problem.minimalViolationValue ≤ ‖c⁽-⁾[problem] x‖ := by
  unfold minimalViolationValue
  refine csInf_le ?_ ⟨x, rfl⟩
  refine ⟨0, ?_⟩
  intro y hy
  rcases hy with ⟨z, rfl⟩
  exact norm_nonneg _

/-- The Chapter 10 minimal violation value is nonnegative. -/
theorem minimalViolationValue_nonneg
    (problem : StandardPenaltyProblem n m) :
    0 ≤ problem.minimalViolationValue := by
  unfold minimalViolationValue
  refine le_csInf ?_ ?_
  · exact Set.range_nonempty _
  · intro y hy
    rcases hy with ⟨z, rfl⟩
    exact norm_nonneg _

/-- Membership in `problem.minimalViolationSet` is equivalent to minimizing the Chapter 10
violation norm on the ambient decision space. -/
theorem mem_minimalViolationSet_iff_isMinOn_constraintViolationNorm
    (problem : StandardPenaltyProblem n m) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ problem.minimalViolationSet ↔
      IsMinOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖c⁽-⁾[problem] y‖) Set.univ x := by
  constructor
  · intro hx
    rw [mem_minimalViolationSet_iff] at hx
    rw [isMinOn_univ_iff]
    intro y
    rw [hx]
    exact problem.minimalViolationValue_le_constraintViolationNorm y
  · intro hx
    rw [mem_minimalViolationSet_iff]
    refine le_antisymm ?_ (problem.minimalViolationValue_le_constraintViolationNorm x)
    refine le_csInf (Set.range_nonempty (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖c⁽-⁾[problem] y‖)) ?_
    intro y hy
    rcases hy with ⟨z, rfl⟩
    exact (isMinOn_univ_iff.mp hx) z

end StandardPenaltyProblem

end
