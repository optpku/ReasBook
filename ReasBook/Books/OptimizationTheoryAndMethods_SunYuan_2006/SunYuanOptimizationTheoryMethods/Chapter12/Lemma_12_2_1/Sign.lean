/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_2_1

/-! # The sign of the penalty parameter in Lemma 12.2.1

One affine inequality and a constant objective suffice. The step of
length two crosses the boundary at step length one. Thus the violation
has right derivative −2 although its initial value is just 1.
-/

noncomputable section

open Filter Topology StandardPenaltyProblem

namespace PenaltySlopeExample

abbrev X := EuclideanSpace ℝ (Fin 1)

def problem : StandardPenaltyProblem 1 1 where
  eqCount := 0
  eqCount_le := by decide
  objective := fun _ => 0
  constraint := fun _ z => z 0 - 1

def d : X := WithLp.toLp 2 (fun _ => 2)

theorem objective :
    HasLineDerivAt ℝ problem.objective (dotProduct (0 : X) d) 0 d := by
  simpa [HasLineDerivAt, problem] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem constraint (i : Fin 1) :
    HasLineDerivAt ℝ (problem.constraint i)
      ((Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ).transpose d) i) 0 d := by
  simpa [HasLineDerivAt, problem, Matrix.toEuclideanLin, d, smul_eq_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const 2).sub_const 1)

theorem kkt : problem.SatisfiesKKT (problem.constraintMap 0) 0 1 0 d 0 := by
  constructor
  · apply (WilsonHanPowellSubproblem.isSearchDirection_iff_mem_and_forall _ _).mpr
    constructor
    · apply (problem.mem_wilsonHanPowellSubproblem_iff _ _ _ _ d).mpr
      rw [mem_feasibleConstraintSet_iff]
      constructor
      · intro i hi
        exact (Nat.not_lt_zero _ hi).elim
      · intro i _
        norm_num [problem, d, linearizedConstraintValue, constraintMap, StandardPenaltyProblem.constraint,
          Matrix.toEuclideanLin]
    · intro d' _
      simp [WilsonHanPowellSubproblem.objective, wilsonHanPowellSubproblem]
  · have he : problem.eqMultiplierBlock 0 = 0 := rfl
    have hi : problem.ineqMultiplierBlock 0 = 0 := rfl
    rw [he, hi]
    simp [wilsonHanPowellSubproblem]
  · intro i
    simp [ineqMultiplierBlock]
  · intro i
    simp [ineqMultiplierBlock]

lemma violation (x : X) :
    (c⁽-⁾[problem] x).l1Norm = |min (x 0 - 1) 0| := by
  simp [EuclideanSpace.l1Norm_eq_sum_abs, constraintViolation, problem]

theorem value (σ : ℝ) :
    oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) 0 d = σ * (-2) := by
  apply HasOneSidedDirectionalDerivAt.oneSidedDirectionalDeriv_eq
  rw [HasOneSidedDirectionalDerivAt]
  have h : HasDerivAt (fun t : ℝ => σ * (1 - t * 2)) (σ * (-2)) 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const 2).const_sub 1).const_mul σ)
  have he : (fun t : ℝ => problem.l1ExactPenalty σ (0 + t • d)) =ᶠ[𝓝 0]
      (fun t => σ * (1 - t * 2)) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    rw [l1ExactPenalty_apply, ← EuclideanSpace.l1Norm_eq, violation]
    have hn : t * 2 - 1 ≤ 0 := by linarith
    simp [problem, d, smul_eq_mul, min_eq_left hn, abs_of_nonpos hn]
  exact (h.congr_of_eventuallyEq he).hasDerivWithinAt

/-- The right-derivative bound (12.2.9) for this KKT point is equivalent
to the sign condition on the penalty weight. -/
theorem bound_iff (σ : ℝ) :
    oneSidedDirectionalDeriv (problem.l1ExactPenalty σ) 0 d ≤
      -dotProduct d (Matrix.toEuclideanLin (0 : Matrix (Fin 1) (Fin 1) ℝ) d)
        - σ * (c⁽-⁾[problem] 0).l1Norm +
        dotProduct (0 : X) (problem.constraintMap 0) ↔ 0 ≤ σ := by
  rw [value, violation]
  norm_num
  constructor <;> intro h <;> linarith

end PenaltySlopeExample

end
