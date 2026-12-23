/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.Growth
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_2_3
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Restart

/-! # Non-degenerate cubic acceleration, restart phase of (4.2.77) -/

noncomputable section

open scoped ConstrainedArgmin Gradient DegreeConditioning FunctionClasses

universe u

namespace NondegenerateCubic

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} {s : ℝ}

abbrev Family (f : E → ℝ) [f ∈ 𝓕₂₃] (scale : ℝ := 2) :=
  (z : E) → AcceleratedCubicNewtonMethod f L[3](f) z scale

/-- The original restart period in (4.2.54). -/
def period (f : E → ℝ) [f ∈ 𝓕₂₃] : ℕ :=
  acceleratedCubicNewtonRestartPeriod σ[3](f) L[3](f)

/-- Endpoints of the restart blocks. -/
def blocks (m : Family f s) (z : E) : ℕ → E :=
  restartedAcceleratedCubicNewtonMethod m σ[3](f) z

@[simp] theorem blocks_zero (m : Family f s) (z : E) : blocks m z 0 = z := by
  simp [blocks]

theorem blocks_succ (m : Family f s) (z : E) (k : ℕ) :
    blocks m z (k + 1) = m (blocks m z k) (period f) :=
  restartedAcceleratedCubicNewtonMethod_succ m _ z k

/-- Size of the block, including the upward rounding. -/
theorem block_bounds (hmin : IsMinOn f Set.univ xStar) (m : Family f s) :
    3 ≤ period f ∧
    (period f : ℝ) ≤ 6 * ((L[3](f) : ℝ) / σ[3](f)) ^ (1 / 3 : ℝ) ∧
    60 * (L[3](f) : ℝ) ≤ σ[3](f) *
      ((period f : ℝ) * (period f + 1 : ℝ) * (period f + 2 : ℝ)) := by
  have hσ := (IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)).2
  exact AcceleratedCubic.block_length hσ (twice_sigma_le hmin (m xStar).objective_mem) rfl

/-- The corrected coefficient still contracts at the original block length.
The extra estimate on the gap will put the output in (4.2.60). -/
theorem one_block_of_test (hmin : IsMinOn f Set.univ xStar) (m : Family f s) (z : E)
    (ht : (m z).blockTest (period f)) :
    ‖m z (period f) - xStar‖ ≤ (9 / 10 : ℝ) * ‖z - xStar‖ ∧
    f (m z (period f)) - f xStar ≤ (L[3](f) : ℝ) / 2 * ‖z - xStar‖ ^ 3 := by
  have hσ := (IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)).2
  have hL : 0 < (L[3](f) : ℝ) :=
    lt_of_lt_of_le (by positivity) (twice_sigma_le hmin (m z).objective_mem)
  obtain ⟨hs, _, hlo⟩ := block_bounds hmin m
  have hden : 60 ≤ (period f : ℝ) * (period f + 1 : ℝ) * (period f + 2 : ℝ) := by
    have hh : (3 : ℝ) ≤ period f := by exact_mod_cast hs
    calc
      _ = (3 : ℝ) * (3 + 1) * (3 + 2) := by norm_num
      _ ≤ _ := by gcongr
  have hc := HasUniformConvexityParameterOfDegree.convexOn_univ (f := f) (p := 2)
  have hrate := (m z).gap_of_blockTest hc hmin (by omega) ht
  refine ⟨AcceleratedCubic.contract hL (norm_nonneg _) (norm_nonneg _)
    (lt_of_lt_of_le (by norm_num) hden) hlo (cubic_growth hmin _) hrate, ?_⟩
  apply hrate.trans
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)).mpr
  have hn : 0 ≤ (L[3](f) : ℝ) * ‖z - xStar‖ ^ 3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hden hn, hn]

/-- Specialization to the doubled estimate-sequence weight. -/
theorem one_block (hmin : IsMinOn f Set.univ xStar) (m : Family f) (z : E) :
    ‖m z (period f) - xStar‖ ≤ (9 / 10 : ℝ) * ‖z - xStar‖ ∧
    f (m z (period f)) - f xStar ≤ (L[3](f) : ℝ) / 2 * ‖z - xStar‖ ^ 3 :=
  one_block_of_test hmin m z ((m z).blockTest_two _)

/-- Only the endpoints of the accelerated blocks before the switch need
a rate certificate. One extra block converts the radius into a gap. -/
def tested (m : Family f s) (z xStar : E) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ 1 + max 0 (Real.log
      ((L[3](f) : ℝ) / σ[2](f) * ‖z - xStar‖) / Real.log (10 / 9)) →
    (m (blocks m z j)).blockTest (period f)

/-- A priori block count with both a distance guarantee and the gap guarantee
(4.2.60). The last block is used to obtain the gap from the radius. -/
theorem entry_of_test (hmin : IsMinOn f Set.univ xStar) (m : Family f s) (z : E)
    (ht : tested m z xStar) :
    ∃ k : ℕ, (k : ℝ) ≤ 2 + max 0 (Real.log
          ((L[3](f) : ℝ) / σ[2](f) * ‖z - xStar‖) / Real.log (10 / 9)) ∧
      (L[3](f) : ℝ) * ‖blocks m z k - xStar‖ ≤ σ[2](f) ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (blocks m z k) - f xStar) ≤ σ[2](f) ^ 3 := by
  obtain ⟨h₂, h₃⟩ := IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)
  let e (k : ℕ) := (L[3](f) : ℝ) / σ[2](f) * ‖blocks m z k - xStar‖
  have hc (k : ℕ)
      (hk : (k : ℝ) ≤ 1 + max 0 (Real.log (e 0) / Real.log (10 / 9))) : e (k + 1) ≤ 9 / 10 * e k := by
    simp only [e, blocks_zero] at hk
    unfold e
    rw [blocks_succ, mul_left_comm (9 / 10 : ℝ)]
    exact mul_le_mul_of_nonneg_left (one_block_of_test hmin m _ (ht k hk)).1 (by positivity)
  obtain ⟨k, hk, he⟩ := AcceleratedCubic.enter_until hc
  simp only [e, blocks_zero] at hk
  have hnext := one_block_of_test hmin m _ (ht k hk)
  have hrad : (L[3](f) : ℝ) * ‖blocks m z k - xStar‖ ≤ σ[2](f) := by
    unfold e at he
    rwa [div_mul_eq_mul_div, div_le_iff₀ h₂, one_mul] at he
  refine ⟨k + 1, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · rw [blocks_succ]
    have hh := mul_le_mul_of_nonneg_left hnext.1 (NNReal.coe_nonneg L[3](f))
    linarith
  · rw [blocks_succ]
    have hh := mul_le_mul_of_nonneg_left hnext.2
      (show 0 ≤ 2 * (L[3](f) : ℝ) ^ 2 by positivity)
    linarith only [hh, pow_le_pow_left₀ (by positivity) hrad 3]

/-- Original interface for the doubled weight. -/
theorem entry (hmin : IsMinOn f Set.univ xStar) (m : Family f) (z : E) :
    ∃ k : ℕ, (k : ℝ) ≤ 2 + max 0 (Real.log
          ((L[3](f) : ℝ) / σ[2](f) * ‖z - xStar‖) / Real.log (10 / 9)) ∧
      (L[3](f) : ℝ) * ‖blocks m z k - xStar‖ ≤ σ[2](f) ∧
      2 * (L[3](f) : ℝ) ^ 2 * (f (blocks m z k) - f xStar) ≤ σ[2](f) ^ 3 :=
  entry_of_test hmin m z (fun j _ => (m (blocks m z j)).blockTest_two _)

end NondegenerateCubic
