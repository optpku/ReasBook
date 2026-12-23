/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4.Counterexample.Iteration
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4

/-!
# A counterexample to the unqualified rate claims in Sun–Yuan §12.1

The primal variables converge to a regular strict solution. Each Newton
system has one solution, and the first acceptable step is used. Nevertheless
the multiplier stays at one instead of approaching the true value zero.
The subsequence hypothesis used in the revised theorems excludes this run.
-/

noncomputable section

namespace LagrangeNewtonExample

open Filter

theorem source (k : ℕ) :
    run.sourcePrimalDualIterate k = (point (scale k), multiplier) :=
  run.sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination
    (fun i _ => live i) k

theorem primal (k : ℕ) : run.sourceIterate k = point (scale k) :=
  congrArg Prod.fst (source k)

theorem dual (k : ℕ) : run.sourceMultiplier k = multiplier :=
  congrArg Prod.snd (source k)

theorem scale_limit : Tendsto scale atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  unfold scale
  simpa only [pow_add, zero_mul] using! h.mul_const ((1/2:ℝ)^3)

theorem distance (k : ℕ) :
    scale k ≤ ‖run.sourceIterate k‖ ∧ ‖run.sourceIterate k‖ ≤ 2 * scale k := by
  rw [primal]
  have hp := scale_pos k
  have he : ‖point (scale k)‖^2 = 16*(scale k^2)^2 + scale k^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
    ring
  have hn := norm_nonneg (point (scale k))
  constructor
  · apply (pow_le_pow_iff_left₀ hp.le hn (show 2 ≠ 0 by decide)).mp
    linarith [sq_nonneg (scale k ^ 2)]
  · apply (pow_le_pow_iff_left₀ hn (by positivity) (show 2 ≠ 0 by decide)).mp
    linarith only [he, sq_nonneg (scale k), mul_le_mul_of_nonneg_left (small k) (sq_nonneg (scale k))]

theorem primal_limit : Tendsto run.sourceIterate atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (distance k).2)
    (by simpa using scale_limit.const_mul 2)

theorem multiplier_ne : multiplier ≠ 0 := by
  intro h
  have he := congrArg (fun v : V => v 0) h
  simp at he

/-- The entire infinite run travels a total of 1/192 in accepted step
lengths even though the direction norm grows without bound. -/
theorem finite_step_sum :
    HasSum (fun k => run.stepSizeAt (k+1)) (1/192 : ℝ) := by
  have h := (hasSum_geometric_of_lt_one (show 0 ≤ (1/4:ℝ) by norm_num)
    (by norm_num)).mul_right (1/4^4 : ℝ)
  norm_num at h
  convert! h using 1
  funext k
  change lagrangeNewtonStepSize (k+1+3) = _
  unfold lagrangeNewtonStepSize
  rw [show k+1+3=k+4 by omega, pow_add]
  norm_num [div_pow, mul_comm]

theorem not_persistent : ¬run.PersistentSteps := by
  intro h
  exact h (fun k _ => live k) finite_step_sum.summable

/-- The multiplier conclusion in Theorem 12.1.4 fails. -/
theorem wrong_multiplier : ¬Tendsto run.sourceMultiplier atTop (nhds 0) := by
  intro h
  rw [show run.sourceMultiplier = fun _ => multiplier from funext dual] at h
  exact multiplier_ne (tendsto_nhds_unique tendsto_const_nhds h)

/-- The extra regular-subsequence assumption is genuinely independent of
the printed assumptions, even with uniqueness at every live step. -/
theorem not_regular : ¬run.HasRegularSubsequence problem := by
  intro h
  exact wrong_multiplier (lagrangeNewtonMethod_multiplier_tendsto problem run 0 0
    h linked ⟨Set.univ, Filter.univ_mem, smooth.contDiffOn⟩
    ⟨Set.univ, Filter.univ_mem, smooth_vector.contDiffOn⟩ primal_limit rank second_order)

def err (k : ℕ) := ‖run.sourceIterate k - 0‖ + ‖run.sourceMultiplier k - 0‖

theorem err_limit : Tendsto err atTop (nhds ‖multiplier‖) := by
  unfold err
  simpa [dual] using primal_limit.norm.add_const ‖multiplier‖

/-- The mixed-order estimate (12.1.38) in Lemma 12.1.5 would force the
primal-dual error to vanish. Its actual limit is positive. -/
theorem not_mixed :
    ¬ ((fun k => err (k+1)) =O[atTop] fun k => ‖run.sourceIterate k - 0‖ * err k) := by
  intro h
  have hz := h.trans_tendsto (by simpa using primal_limit.norm.mul err_limit)
  have he : Tendsto (fun k => err (k+1)) atTop (nhds ‖multiplier‖) :=
    err_limit.comp (tendsto_add_atTop_nat 1)
  exact multiplier_ne (norm_eq_zero.mp (tendsto_nhds_unique he hz))

/-- The first rate claim in Theorem 12.1.6 already fails. -/
theorem not_little_o :
    ¬ ((fun k => ‖run.sourceIterate (k+1) - 0‖) =o[atTop] fun k => ‖run.sourceIterate k - 0‖) := by
  intro h
  obtain ⟨k, hk⟩ := (h.bound (by norm_num : (0:ℝ) < 1/8)).exists
  simp only [sub_zero, norm_norm] at hk
  have hh := (distance (k+1)).1
  rw [scale_succ] at hh
  linarith only [hh, hk, (distance k).2, scale_pos k]

theorem not_superlinear : ¬ HasSuperlinearConvergenceTo run.sourceIterate 0 :=
  fun h => not_little_o h.isLittleO

/-- Even the shifted product claim (12.1.41) fails for every fixed history
length. Each distance is at most one, while a fixed shift only removes a
fixed fraction of the starting distance. -/
theorem not_product (p : ℕ) :
    ¬ ((fun k => ‖run.sourceIterate (k+(p+1)) - 0‖) =o[atTop]
      fun k => ∏ j ∈ Finset.range (p+1), ‖run.sourceIterate (k+j) - 0‖) := by
  intro h
  let a := (1/2:ℝ)^(p+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨k, hk⟩ := (h.bound (show 0 < a/4 by positivity)).exists
  have hle (i : ℕ) : ‖run.sourceIterate i‖ ≤ 1 := by
    apply (distance i).2.trans
    nlinarith only [small i, sq_nonneg (scale i - 1/2)]
  simp only [sub_zero, norm_norm] at hk
  simp only [Real.norm_eq_abs, abs_of_nonneg
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))] at hk
  have hprod : (∏ j ∈ Finset.range (p+1), ‖run.sourceIterate (k+j)‖) ≤
      ‖run.sourceIterate k‖ := by
    rw [Finset.prod_range_succ', Nat.add_zero]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hle _))
  have hscale : scale (k+(p+1)) = scale k * a := by
    unfold scale a
    rw [show k + (p+1) + 3 = k + 3 + (p+1) by omega, pow_add]
  have hl := (distance (k+(p+1))).1
  rw [hscale] at hl
  have hh := hk.trans (mul_le_mul_of_nonneg_left (hprod.trans (distance k).2)
    (show 0 ≤ a/4 by positivity))
  linarith only [hl, hh, mul_pos (scale_pos k) ha]

/-- A single smooth two-dimensional instance with exact stopping and
minimal quartering counts contradicts the three unqualified assertions. -/
theorem counterexample :
    run.IsFor problem W ∧
    ContDiff ℝ 3 problem.objective ∧ ContDiff ℝ 3 problem.constraintVector ∧
    (∀ k, ¬ run.terminatedAt k) ∧
    (∀ k p v, run.directionEquation k (run.iterate k) (run.multiplier k) p v = 0 →
      p = run.pointDirection k ∧ v = run.multiplierDirection k) ∧
    Tendsto run.sourceIterate atTop (nhds 0) ∧
    Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix 0)) ∧
    problem.toStandardPenaltyProblem.SecondOrderSufficientCondition 0 0 ∧
    ¬ Tendsto run.sourceMultiplier atTop (nhds 0) ∧
    (¬ ((fun k => err (k+1)) =O[atTop] fun k => ‖run.sourceIterate k - 0‖ * err k)) ∧
    ¬ HasSuperlinearConvergenceTo run.sourceIterate 0 :=
  ⟨linked, smooth, smooth_vector, live, only_direction, primal_limit, rank, second_order,
    wrong_multiplier, not_mixed, not_superlinear⟩

end LagrangeNewtonExample
