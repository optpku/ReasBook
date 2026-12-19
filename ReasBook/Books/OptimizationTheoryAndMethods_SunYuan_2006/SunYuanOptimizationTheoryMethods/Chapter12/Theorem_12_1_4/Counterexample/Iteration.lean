/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4.Counterexample.System

/-! # The exact quartering counts and the infinite Lagrange-Newton run -/

noncomputable section

namespace LagrangeNewtonExample

def scale (k : ℕ) : ℝ := (1/2)^(k+3)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scale_succ (k : ℕ) : scale (k+1) = scale k / 2 := by
  unfold scale
  rw [show k + 1 + 3 = k + 3 + 1 by omega, pow_succ]
  ring

theorem scale_sq (k : ℕ) : scale k^2 = lagrangeNewtonStepSize (k+3) := by
  unfold scale lagrangeNewtonStepSize
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num [div_pow]

theorem small (k : ℕ) : scale k ^ 2 ≤ 1/64 := by
  rw [scale_sq, lagrangeNewtonStepSize]
  have h : (64:ℝ) ≤ 4^(k+3) := by
    calc
      _ = (4:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  gcongr

theorem earlier (k j : ℕ) (hj : j < k+3) :
    4*scale k ^ 2 ≤ lagrangeNewtonStepSize j := by
  rw [scale_sq, lagrangeNewtonStepSize, lagrangeNewtonStepSize]
  have h : (4:ℝ)^j * 4 ≤ 4^(k+3) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hj
  field_simp
  linarith

theorem advance (k : ℕ) :
    lagrangeNewtonTrialPoint (point (scale k)) (step (scale k))
      (lagrangeNewtonStepSize (k+3)) = point (scale (k+1)) := by
  have h := scale_pos k
  rw [← scale_sq, scale_succ, lagrangeNewtonTrialPoint]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

theorem quartering (k : ℕ) :
    IsLagrangeNewtonAcceptedStep (lagrangeNewtonMeritFunction problem) (1/2)
      (point (scale k)) multiplier (step (scale k)) 0 (k+3) := by
  constructor
  · unfold lagrangeNewtonSufficientDecrease lagrangeNewtonTrialMultiplier
    rw [advance, smul_zero, add_zero, merit_eq, merit_eq, point₀, point₁, point₀, point₁,
      ← scale_sq, scale_succ]
    exact accepted (small k)
  · intro j hj
    unfold lagrangeNewtonSufficientDecrease lagrangeNewtonTrialMultiplier
    rw [smul_zero, add_zero, merit_eq, merit_eq, not_le]
    have he : lagrangeNewtonTrialPoint (point (scale k)) (step (scale k))
        (lagrangeNewtonStepSize j) =
        !₂[-4*scale k^2+3*lagrangeNewtonStepSize j, scale k-lagrangeNewtonStepSize j/(2*scale k)] := by
      ext i
      fin_cases i <;> simp [lagrangeNewtonTrialPoint] <;> ring
    rw [he]
    exact rejected (scale_pos k) (small k) (earlier k j hj)

/-- All recorded fields refer to the original objective, derivatives and
backtracking procedure. In particular the scheduled counts are minimal. -/
def run : LagrangeNewtonMethod X V where
  meritFunction := lagrangeNewtonMeritFunction problem
  beta := 1/2
  tolerance := 0
  initialPoint := point (scale 1)
  initialMultiplier := multiplier
  iterate k := point (scale k)
  multiplier _ := multiplier
  directionEquation := lagrangeNewtonDirectionEquation problem W
  pointDirection k := step (scale k)
  multiplierDirection _ := 0
  quarteringCount k := k+3
  beta_mem := by norm_num
  tolerance_nonneg := le_rfl
  iterate_one := rfl
  multiplier_one := rfl
  directionsSolveEquation k _ _ := solves k (scale_pos k)
  stop_or_step k _ :=
    Or.inr ⟨quartering k, (advance k).symm, by simp [lagrangeNewtonTrialMultiplier]⟩

theorem linked : run.IsFor problem W := ⟨rfl,rfl,rfl⟩

theorem live (k : ℕ) : ¬run.terminatedAt k := by
  change ¬ lagrangeNewtonMeritFunction problem (point (scale k)) multiplier ≤ 0
  rw [merit_eq, point₀, point₁]
  linarith [(bounds (small k)).1, sq_nonneg (scale k)]

theorem only_direction (k : ℕ) (p : X) (v : V)
    (h : run.directionEquation k (run.iterate k) (run.multiplier k) p v = 0) :
    p = run.pointDirection k ∧ v = run.multiplierDirection k :=
  unique k (scale_pos k) (small k) p v h

end LagrangeNewtonExample
