/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2.DifferentialData
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_6.ArmijoSequence

noncomputable section

section

variable {m n : ℕ}

/-- The Levenberg-Marquardt direction with identity scaling matrix. -/
def levenbergMarquardtDirection
    (r : Point n → Residual m) (μ : ℝ) (x : Point n) : Point n :=
  scaledLevenbergMarquardtDirection
    (residualJacobianMatrix r) r (fun _ : Point n ↦ (1 : MatrixN n)) μ x

/-- Unfolding formula for `levenbergMarquardtDirection`. -/
theorem levenbergMarquardtDirection_eq
    (r : Point n → Residual m) (μ : ℝ) (x : Point n) :
    levenbergMarquardtDirection r μ x =
      scaledLevenbergMarquardtDirection
        (residualJacobianMatrix r) r (fun _ : Point n ↦ (1 : MatrixN n)) μ x :=
  rfl

/-- A raw identity-scaled Levenberg-Marquardt recurrence with nonnegative damping parameters.
This records only the full-step update equation, not the extra accepted-step semantics used by
the Chapter 7 global-convergence argument. -/
structure IsLevenbergMarquardtSequence
    (r : Point n → Residual m) (x : ℕ → Point n) (μ : ℕ → ℝ) where
  mu_nonneg : ∀ k : ℕ, 0 ≤ μ k
  update_eq :
    ∀ k : ℕ,
      x (k + 1) = x k + levenbergMarquardtDirection r (μ k) (x k)

/-- A source-faithful Chapter 7 Levenberg-Marquardt run extends the raw full-step recurrence by
the monotone objective decrease used immediately in the proof of Theorem 7.3.7. The theorem's
global level-set, finiteness, positive-definiteness, and damping-bound assumptions stay outside
this owner. -/
structure IsChapter7LevenbergMarquardtSequence
    (r : Point n → Residual m) (x : ℕ → Point n) (μ : ℕ → ℝ)
    extends IsLevenbergMarquardtSequence r x μ where
  objective_nonincrease :
    ∀ k : ℕ,
      nonlinearLeastSquaresObjective r (x (k + 1)) ≤
        nonlinearLeastSquaresObjective r (x k)

namespace IsLevenbergMarquardtSequence

variable {r : Point n → Residual m} {x : ℕ → Point n} {μ : ℕ → ℝ}

/-- Source-semantic expansion of `IsLevenbergMarquardtSequence`. -/
theorem spec
    (run : IsLevenbergMarquardtSequence r x μ) :
    (∀ k : ℕ, 0 ≤ μ k) ∧
      ∀ k : ℕ,
        x (k + 1) = x k + levenbergMarquardtDirection r (μ k) (x k) :=
  ⟨run.mu_nonneg, run.update_eq⟩

/-- A monotone descent sequence for the least-squares objective stays in its initial sublevel
set. -/
theorem mem_initialSublevelSet_of_objectiveAntitone
    (hObjectiveAntitone :
      Antitone (fun k : ℕ ↦ nonlinearLeastSquaresObjective r (x k))) :
    ∀ k : ℕ,
      x k ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) (x 0) := by
  intro k
  rw [mem_initialSublevelSet]
  exact hObjectiveAntitone (Nat.zero_le k)

/-- A Levenberg-Marquardt sequence with monotone objective values stays in its initial
sublevel set. -/
theorem mem_initialSublevelSet
    (hObjectiveAntitone :
      Antitone (fun k : ℕ ↦ nonlinearLeastSquaresObjective r (x k))) :
    ∀ k : ℕ,
      x k ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) (x 0) :=
  mem_initialSublevelSet_of_objectiveAntitone hObjectiveAntitone

/-- The source proof of Theorem 7.3.7 uses one-step objective decrease to conclude that the
objective values form an antitone sequence. -/
theorem objective_antitone_of_objective_nonincrease
    (hObjectiveNonincrease :
      ∀ k : ℕ,
        nonlinearLeastSquaresObjective r (x (k + 1)) ≤
          nonlinearLeastSquaresObjective r (x k)) :
    Antitone (fun k : ℕ ↦ nonlinearLeastSquaresObjective r (x k)) :=
  antitone_nat_of_succ_le hObjectiveNonincrease

/-- If the Chapter 7 iterative function is monotone along a raw Levenberg-Marquardt sequence,
then the iterates stay in the initial nonlinear least-squares sublevel set. -/
theorem mem_initialSublevelSet_of_objective_nonincrease
    (hObjectiveNonincrease :
      ∀ k : ℕ,
        nonlinearLeastSquaresObjective r (x (k + 1)) ≤
          nonlinearLeastSquaresObjective r (x k)) :
    ∀ k : ℕ,
      x k ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) (x 0) :=
  mem_initialSublevelSet (objective_antitone_of_objective_nonincrease hObjectiveNonincrease)

end IsLevenbergMarquardtSequence

namespace IsChapter7LevenbergMarquardtSequence

variable {r : Point n → Residual m} {x : ℕ → Point n} {μ : ℕ → ℝ}

/-- Source-semantic expansion of `IsChapter7LevenbergMarquardtSequence`. -/
theorem spec
    (run : IsChapter7LevenbergMarquardtSequence r x μ) :
    (∀ k : ℕ, 0 ≤ μ k) ∧
      (∀ k : ℕ,
        x (k + 1) = x k + levenbergMarquardtDirection r (μ k) (x k)) ∧
      ∀ k : ℕ,
        nonlinearLeastSquaresObjective r (x (k + 1)) ≤
          nonlinearLeastSquaresObjective r (x k) :=
  ⟨run.toIsLevenbergMarquardtSequence.mu_nonneg,
    run.toIsLevenbergMarquardtSequence.update_eq,
    run.objective_nonincrease⟩

/-- The monotone objective decrease stored by a Chapter 7 Levenberg-Marquardt run yields an
antitone least-squares objective sequence. -/
theorem objective_antitone
    (run : IsChapter7LevenbergMarquardtSequence r x μ) :
    Antitone (fun k : ℕ ↦ nonlinearLeastSquaresObjective r (x k)) :=
  IsLevenbergMarquardtSequence.objective_antitone_of_objective_nonincrease
    run.objective_nonincrease

/-- A source-faithful Chapter 7 Levenberg-Marquardt run stays in its initial nonlinear
least-squares sublevel set. -/
theorem mem_initialSublevelSet
    (run : IsChapter7LevenbergMarquardtSequence r x μ) :
    ∀ k : ℕ,
      x k ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) (x 0) :=
  IsLevenbergMarquardtSequence.mem_initialSublevelSet_of_objective_nonincrease
    run.objective_nonincrease

end IsChapter7LevenbergMarquardtSequence

end
