/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_11.ScaledHessian

/-!
# Unbounded Wolfe steps can defeat square-root scaling

The curvature direction has exactly the square root of the negative
least eigenvalue as its length, with clipping inactive. Although both
directions vanish, the accepted scalar step grows like 8^k. The actual
iterates alternate between neighborhoods of the two global minimizers.
-/

noncomputable section

namespace SunYuan.ScaledWells

open Filter Topology Module.End
open SunYuan.WolfeWells (W r a b x root alt b_pos b_succ even_limit odd_limit no_limit)
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem step_pos (k : ℕ) : 0 < α k := inv_pos.mpr (pow_pos (b_pos k) _)

theorem step_unbounded : Tendsto α atTop atTop := by
  have ha : α = fun k => (8:ℝ)^k := by
    ext k
    rw [α, b, ← pow_mul, mul_comm k 3, pow_mul, ← inv_pow]
    norm_num
  rw [ha]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem displacement (k : ℕ) : α k • d k = WolfeWells.d k := by
  have hb := b_pos k
  rw [α, d, inv_smul_smul₀ (by positivity)]

theorem step (k : ℕ) :
    x (k+1) = negativeCurvatureSearchPath (x k) (s k) (d k) (α k) := by
  rw [negativeCurvatureSearchPath, displacement, WolfeWells.step,
    negativeCurvatureSearchPath, one_pow, one_smul, one_smul]
  have hb := b_pos k
  congr 1
  ext i
  fin_cases i <;> simp [WolfeWells.s, s, α, W]
  field_simp

theorem finalSlope (k : ℕ) :
    negativeCurvaturePathSlope F (x k) (s k) (d k) (α k) = -(b k^11)/256 := by
  rw [negativeCurvaturePathSlope, ← step, grad, b_succ]
  have hb := b_pos k
  simp [s, d, α, WolfeWells.d, W, PiLp.inner_apply, Fin.sum_univ_two]
  field_simp
  ring

theorem run : IsBoundedNegativeCurvatureDirectionSequenceOn
    F Set.univ (x 0) x s d α (1/4) (1/2) := by
  refine ⟨rfl, fun _ => Set.mem_univ _, by constructor <;> norm_num,
    by constructor <;> norm_num, step_pos, step, ?_, neg_grad, ?_, norm_le, ?_, ?_⟩
  · intro k
    have hp := b_pos k
    refine Or.inl ⟨?_, by rw [pair_s]; linarith [show 0 ≤ (b k)^14 by positivity],
      (pair_d k).le⟩
    change hessianQuadraticAt F (x k) (d k) < 0
    rw [curve]
    exact neg_neg_of_pos (pow_pos hp _)
  · refine ⟨1, zero_lt_one, fun k => ?_⟩
    rw [neg_grad, norm_neg, inner_neg_left, real_inner_self_eq_norm_sq]
    simp
  · intro k
    have hp := b_pos k
    have hb : b k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hw : 1 ≤ ω^2 := one_le_pow₀ (by linarith [frequency])
    have hh : (α k)^2 * negativeCurvatureInitialCurvature F (x k) (s k) (d k) =
        -(b k^8)/2 - b k^6 := by
      rw [initial, α]
      field_simp
    rw [value, value, b_succ, mul_assoc, hh]
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_one₀ hp.le hb (n := 2)) (show 0 ≤ (b k)^6 by positivity),
      mul_le_mul_of_nonneg_left hw (show 0 ≤ (b k)^6 by positivity),
      show 0 ≤ (b k)^6 by positivity]
  · intro k
    have hp := b_pos k
    have he : α k * negativeCurvatureInitialCurvature F (x k) (s k) (d k) =
        -(b k^11)/2 - b k^9 := by
      rw [initial, α]
      field_simp
    rw [pair_d, he, finalSlope]
    linarith [show 0 ≤ (b k)^9 by positivity, show 0 ≤ (b k)^11 by positivity]

theorem global_min {t : ℝ} (ht : t * (t-1) = 0) : IsMinOn F Set.univ (W t 0) := by
  intro z _
  have hz : F (W t 0) = 0 := by simp [F, r, W, ht, profile]
  rw [hz]
  exact (show 0 ≤ 8 * r z ^ 4 + (z 1)^6 by positivity).trans (lower z)

/-- All the scaled convergence hypotheses with c = C = 1 hold except
for the uniform upper bound on the accepted steps. -/
theorem scaled_counterexample :
    ContDiffOn ℝ 2 F Set.univ ∧ IsCompact (negativeCurvatureLevelSet Set.univ F (x 0)) ∧
    Set.Finite (negativeCurvatureStationaryPointsInLevelSet Set.univ F (x 0)) ∧
    IsBoundedNegativeCurvatureDirectionSequenceOn F Set.univ (x 0) x s d α (1/4) (1/2) ∧
    (∀ k, IsLeast {v : ℝ | HasEigenvalue (Matrix.toEuclideanLin (hessianMatrixAt F (x k))) v}
      (μ k)) ∧ (∀ k, hessianAt F (x k) (d k) = μ k • d k) ∧
    (∀ k, μ k < 0) ∧ (∀ k, ‖d k‖ ^ 2 = -μ k) ∧
    (∀ k, min 1 (max (-μ k) 0) ≤ ‖d k‖^2) ∧
    (∀ k, ‖d k‖^2 ≤ max (-μ k) 0) ∧
    Tendsto α atTop atTop ∧ (∀ k, ‖α k • d k‖ = 1) ∧ (∀ z, ¬ Tendsto x atTop (𝓝 z)) ∧
    IsMinOn F Set.univ (W 0 0) ∧ IsMinOn F Set.univ (W 1 0) ∧
    Tendsto (fun k => x (2*k)) atTop (𝓝 (W 0 0)) ∧
    Tendsto (fun k => x (2*k+1)) atTop (𝓝 (W 1 0)) := by
  have hm (k : ℕ) : μ k < 0 := neg_neg_of_pos (pow_pos (b_pos k) _)
  refine ⟨smooth.contDiffOn, compact _, finite _, run, least, direction, hm, exact_size, ?_, ?_,
    step_unbounded, ?_, no_limit, global_min (by norm_num), global_min (by norm_num),
    even_limit, odd_limit⟩
  · intro k
    rw [exact_size, max_eq_left (neg_pos.mpr (hm k)).le]
    exact min_le_right _ _
  · intro k
    rw [exact_size]; exact le_max_left _ _
  intro k
  rw [displacement, WolfeWells.dir_norm]

end SunYuan.ScaledWells
