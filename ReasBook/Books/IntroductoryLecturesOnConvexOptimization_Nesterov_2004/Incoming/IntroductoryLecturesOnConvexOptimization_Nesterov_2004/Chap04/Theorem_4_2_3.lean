/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_33
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_2_5
import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairHessian
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Estimate
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Balance
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Initial
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Acute
import ReasLib.Optimization.Algorithms.AcceleratedCubic.AxisProjection
import ReasLib.Optimization.Algorithms.AcceleratedCubic.LineOrientation
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Terminal

/-!
# Nesterov, Theorem 4.2.3 and the sufficient condition (4.2.43)

At k = 3 the squared ratio in the line after (4.2.44) is 2/5 < 4/9.
We give a finite-horizon estimate allowing the actual geometry of each step,
its specialization to (4.2.46), and a uniform estimate with C = (6+3√2)L₃.
The latter changes only the estimate function.
-/
noncomputable section

open scoped Gradient CubicRegularizationModelNotation ConstrainedArgmin

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable {σ : ℝ}

/-- Helper for Text 4.2.3: the accumulated weights of the accelerated cubic Newton method have
the closed form `A_k = k (k + 1) (k + 2) / 6` for every `k ≥ 1`. -/
private lemma acceleratedCubicRegularization_A_closed_form
    {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ)
    (k : ℕ) (hk : 1 ≤ k) :
    method.A k = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 6 := by
  refine Nat.le_induction ?_ ?_ k hk
  · -- The initial accumulated weight is exactly `A₁ = 1`.
    norm_num [method.A_one]
  · intro n hn ih
    -- The recursive update adds the textbook coefficient `a_k`.
    rw [method.A_succ n hn, ih, acceleratedCubicNewtonWeight_def]
    norm_num [Nat.cast_add, Nat.cast_one]
    ring_nf

/-- Helper for Text 4.2.3: multiplying the interpolation point `y_k` by `A_{k+1}` recovers the
affine combination `A_k x_k + a_k v_k`. -/
private lemma acceleratedCubicRegularization_interpolation_weight_identity
    {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ)
    (k : ℕ) (hk : 1 ≤ k) :
    (method.A (k + 1)) • acceleratedCubicNewtonInterpolationPoint method method.v k =
      (method.A k) • method k + acceleratedCubicNewtonWeight k • method.v k := by
  have hk_succ : 1 ≤ k + 1 := Nat.le_trans hk (Nat.le_succ k)
  have hk3_ne : (k : ℝ) + 3 ≠ 0 := by
    positivity
  have hA_k := acceleratedCubicRegularization_A_closed_form method k hk
  have hA_succ := acceleratedCubicRegularization_A_closed_form method (k + 1) hk_succ
  have hxcoeff :
      method.A (k + 1) * ((k : ℝ) / ((k : ℝ) + 3)) = method.A k := by
    -- Route correction: after multiplying by `A_{k+1}`, the `x_k` coefficient is `A_k`.
    rw [hA_succ, hA_k]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hk3_ne]
    ring_nf
  have hvcoeff :
      method.A (k + 1) * (3 / ((k : ℝ) + 3)) = acceleratedCubicNewtonWeight k := by
    -- The `v_k` coefficient is exactly `a_k`, not `3 a_k`.
    rw [hA_succ, acceleratedCubicNewtonWeight_def]
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hk3_ne]
    ring_nf
  -- Expand the interpolation point and rewrite both scalar coefficients separately.
  rw [acceleratedCubicNewtonInterpolationPoint_def, smul_add, smul_smul, smul_smul, hxcoeff,
    hvcoeff]


/-- Helper for Text 4.2.3: every estimating function is majorized by
`A_k f(z) + (σ + 2 / 9) L₃ ‖z - x₀‖^3`. -/
private lemma acceleratedCubicRegularization_psi_upper_bound
    {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (hk : 1 ≤ k) (z : E) :
    method.psi k z ≤
      method.A k * f z + ((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖z - x0‖ ^ (3 : ℕ) := by
  refine Nat.le_induction ?_ ?_ k hk
  · have htrial_model :
        f (method 1) ≤
          cubicRegularizationQuadraticApproximation f (L3 : ℝ) x0 (method 1) := by
      -- The Taylor error upper bound places the objective below the cubic model at `x₁`.
      have herror :=
        HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le
          method.objective_mem x0 (method 1)
      rw [cubicRegularizationQuadraticApproximation_apply]
      linarith [(abs_le.mp herror).2]
    have hl := method.objective_mem.toHessianLipschitzOn isOpen_univ convex_univ
    have he := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn hl method.x_one_isMinOn
    have hu := CubicComparison.unit_step_le hl hf_conv he htrial_model z
    rw [method.psi_one, method.A_one]
    linarith only [hu]
  · intro n hn ih
    have hdiff :
        DifferentiableWithinAt ℝ f Set.univ (method (n + 1)) := by
      exact
        ((method.contDiff.contDiffAt (x := method (n + 1))).differentiableAt (by norm_num)).differentiableWithinAt
    have hsupport :
        f (method (n + 1)) +
            inner ℝ (∇ f (method (n + 1))) (z - method (n + 1)) ≤
          f z := by
      -- Convexity bounds the affine minorant at `x_{k+1}` by the target value `f z`.
      have hplane :=
        hf_conv.lower_tangent_plane (method (n + 1)) (by simp) hdiff z (by simp)
      simpa [gradientWithin, gradient, fderivWithin_univ] using hplane
    have hweight_nonneg : 0 ≤ acceleratedCubicNewtonWeight n := by
      rw [acceleratedCubicNewtonWeight_def]
      positivity
    have hmodel :
        acceleratedCubicNewtonWeight n *
            (f (method (n + 1)) +
              inner ℝ (∇ f (method (n + 1))) (z - method (n + 1))) ≤
          acceleratedCubicNewtonWeight n * f z := by
      exact mul_le_mul_of_nonneg_left hsupport hweight_nonneg
    -- Insert the induction hypothesis into the recursive formula for `ψ_{k+1}`.
    calc
      method.psi (n + 1) z
          = method.psi n z +
              acceleratedCubicNewtonWeight n *
                (f (method (n + 1)) +
                  inner ℝ (∇ f (method (n + 1))) (z - method (n + 1))) := by
            rw [method.psi_succ hn]
      _ ≤
          (method.A n * f z +
              ((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖z - x0‖ ^ (3 : ℕ)) +
            acceleratedCubicNewtonWeight n * f z :=
            add_le_add ih hmodel
      _ = method.A (n + 1) * f z +
            ((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖z - x0‖ ^ (3 : ℕ) := by
            rw [method.A_succ n hn]
            ring

/-- Helper for Text 4.2.3: the estimating-function minimum controls the objective value by
`A_k f(x_k) ≤ ψ_k(v_k)`. -/
private lemma acceleratedCubicRegularization_value_lower_one
    {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 0 ≤ σ) :
    method.A 1 * f (method 1) ≤ method.psi 1 (method.v 1) := by
  -- At the first stage, `ψ₁` is `f(x₁)` plus a nonnegative cubic penalty.
  rw [method.psi_one, method.A_one]
  have hpenalty_nonneg : 0 ≤ σ * (L3 : ℝ) * ‖method.v 1 - x0‖ ^ (3 : ℕ) := by
    positivity
  linarith

private lemma acceleratedCubicRegularization_support_at_next_iterate
    {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (z : E) :
    f (method (k + 1)) +
        inner ℝ (∇ f (method (k + 1))) (z - method (k + 1)) ≤
      f z := by
  have hdiff :
      DifferentiableWithinAt ℝ f Set.univ (method (k + 1)) := by
    exact
      ((method.contDiff.contDiffAt (x := method (k + 1))).differentiableAt (by norm_num)).differentiableWithinAt
  -- Convexity compares `f z` against the tangent plane at `x_{k+1}`.
  simpa [gradientWithin, gradient, fderivWithin_univ] using
    hf_conv.lower_tangent_plane
      (method (k + 1))
      (by simp)
      hdiff
      z
      (by simp)

/-- Either the numerical coefficient test or one of two local geometric tests
allows an estimate update. The tests do not refer to the function values. -/
def AcceleratedCubicNewtonMethod.admissibleAt
    {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (k : ℕ) : Prop :=
  ((k : ℝ) + 1) * (k + 2) ≤ σ * CubicGrowth.modulus * (k + 3) ^ 2 ∨
    2 * ‖m.v (k + 1) - m.v k‖ ≤ 3 * ‖m.v k - x0‖ ∨
    ‖m.v (k + 1) - m.v k‖ ≤ ‖m.v (k + 1) - x0‖

private theorem cubic_weight_condition {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) {k : ℕ} (hk : 1 ≤ k) {β : ℝ}
    (hb : ((k : ℝ) + 1) * (k + 2) ≤ β * (k + 3) ^ 2) :
    2 * acceleratedCubicNewtonWeight k ^ 3 ≤ 9 * β * m.A (k + 1) ^ 2 := by
  rw [acceleratedCubicNewtonWeight_def,
    acceleratedCubicRegularization_A_closed_form m _ (show 1 ≤ k + 1 by omega)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hb
    (sq_nonneg (((k : ℝ) + 1) * (k + 2)))]

private theorem cubic_increment {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    {k : ℕ} (hk : 1 ≤ k) (ht : m.admissibleAt k) :
    let g := ∇ f (m (k + 1))
    let y := acceleratedCubicNewtonInterpolationPoint m m.v k
    0 ≤ m.psi k (m.v (k + 1)) - m.psi k (m.v k) +
      m.A (k + 1) * inner ℝ g (y - m (k + 1)) +
      acceleratedCubicNewtonWeight k * inner ℝ g (m.v (k + 1) - m.v k) := by
  let y := acceleratedCubicNewtonInterpolationPoint m m.v k
  have hm : IsMinOn (fun z => m.affinePart k z + σ * (L3 : ℝ) * ‖z - x0‖ ^ 3)
      Set.univ (m.v k) := by
    simpa only [show m.psi k = (fun z => m.affinePart k z + σ * (L3 : ℝ) * ‖z - x0‖ ^ 3)
      from funext (m.psi_apply k)] using m.psi_isMin hk
  have ha : 0 ≤ acceleratedCubicNewtonWeight k := by
    rw [acceleratedCubicNewtonWeight_def]
    positivity
  have hA : 0 ≤ m.A (k + 1) := by
    rw [acceleratedCubicRegularization_A_closed_form m _ (by omega)]
    positivity
  have hT : m (k + 1) ∈ argmin[Set.univ]
      (cubicRegularizationQuadraticApproximation f (2 * (L3 : ℝ)) y) :=
    ⟨Set.mem_univ _, m.x_succ_isMinOn hk⟩
  have hp := cubicRegularization_gradientPairing_ge_sqrt_mul_gradientNorm_rpow_threeHalves
    m.objective_mem le_rfl hT
  have hz (h : (L3 : ℝ) = 0) : ‖∇ f (m (k + 1))‖ = 0 := by
    have hh := cubic_step_radius_sq_lower_bound m.objective_mem le_rfl hT
    rw [h] at hh
    linarith [norm_nonneg (∇ f (m (k + 1)))]
  have hw : ((k : ℝ) + 1) * (k + 2) ≤ σ * (k + 3) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hσ (sq_nonneg ((k : ℝ) + 3))
    linarith [Nat.cast_nonneg (α := ℝ) k]
  dsimp only
  rw [m.psi_apply, m.psi_apply]
  apply AcceleratedCubic.compensation_sharp ha hA L3.coe_nonneg
    (zero_le_one.trans hσ) hm hz hp (cubic_weight_condition m hk hw)
  exact ht.imp_left fun h => cubic_weight_condition m hk h

private theorem cubic_lower_step {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (hk : 1 ≤ k) (ht : m.admissibleAt k)
    (ih : m.A k * f (m k) ≤ m.psi k (m.v k)) :
    m.A (k + 1) * f (m (k + 1)) ≤ m.psi (k + 1) (m.v (k + 1)) := by
  have hA : 0 ≤ m.A k := by
    rw [acceleratedCubicRegularization_A_closed_form m k hk]
    positivity
  have hconv := mul_le_mul_of_nonneg_left
    (acceleratedCubicRegularization_support_at_next_iterate m hf k (m k)) hA
  have hpair := congrArg (fun z => inner ℝ (∇ f (m (k + 1))) z)
    (acceleratedCubicRegularization_interpolation_weight_identity m k hk)
  have hincr := cubic_increment m hσ hk ht
  rw [m.psi_succ hk]
  simp only [inner_sub_right, inner_add_right, inner_smul_right, m.A_succ k hk]
    at hpair hincr hconv ⊢
  linarith only [ih, hpair, hincr, hconv]

private theorem cubic_lower {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    (hf : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 1 ≤ k)
    (hs : ∀ j, 1 ≤ j → j < k → m.admissibleAt j) :
    m.A k * f (m k) ≤ m.psi k (m.v k) := by
  induction k, hk using Nat.le_induction with
  | base => exact acceleratedCubicRegularization_value_lower_one m (zero_le_one.trans hσ)
  | succ n hn ih =>
    exact cubic_lower_step m hσ hf hn (hs n hn (by omega))
      (ih fun j hj hjn => hs j hj (by omega))

/-- The finite-horizon estimate under the weight or geometric check. -/
theorem acceleratedCubicRegularization_gap_sharp
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (hk : 1 ≤ k)
    (ht : ∀ j, 1 ≤ j → j < k → method.admissibleAt j) :
      f (method k) - f xStar ≤
        ((6 * σ + 4 / 3) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hupper :
      method.psi k xStar ≤
        method.A k * f xStar +
          ((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖x0 - xStar‖ ^ (3 : ℕ) := by
    -- Evaluate the estimating-sequence majorization at the minimizer `xStar`.
    simpa [norm_sub_rev] using
      acceleratedCubicRegularization_psi_upper_bound method hf_conv k hk xStar
  have hmin :
      method.psi k (method.v k) ≤ method.psi k xStar := by
    -- The distinguished point `v_k` is the global minimizer of `ψ_k`.
    exact method.psi_isMin hk (by simp)
  have hvalue :
      method.A k * f (method k) ≤ method.A k * f xStar +
        ((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖x0 - xStar‖ ^ (3 : ℕ) := by
    exact le_trans (le_trans (cubic_lower method hσ hf_conv k hk ht) hmin) hupper
  have hgap_mul :
      method.A k * (f (method k) - f xStar) ≤
        ((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖x0 - xStar‖ ^ (3 : ℕ) := by
    linarith
  have hk_pos_nat : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hk_pos : 0 < (k : ℝ) := by
    exact_mod_cast hk_pos_nat
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have hA_pos : 0 < method.A k := by
    rw [acceleratedCubicRegularization_A_closed_form method k hk]
    positivity
  have hdivide :
      f (method k) - f xStar ≤
        (((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖x0 - xStar‖ ^ (3 : ℕ)) / method.A k := by
    -- Divide the scaled gap estimate by the positive weight `A_k`.
    refine (le_div_iff₀ hA_pos).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hgap_mul
  calc
    f (method k) - f xStar ≤
        (((σ + 2 / 9 : ℝ) * (L3 : ℝ)) * ‖x0 - xStar‖ ^ (3 : ℕ)) / method.A k := hdivide
    _ =
        ((6 * σ + 4 / 3) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          rw [acceleratedCubicRegularization_A_closed_form method k hk]
          field_simp [hk_pos.ne', hk1_ne, hk2_ne]
          ring

/-- The coarser numerator is kept for compatibility with the earlier estimate. -/
theorem acceleratedCubicRegularization_gap_of_admissible
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (hk : 1 ≤ k)
    (ht : ∀ j, 1 ≤ j → j < k → method.admissibleAt j) :
      f (method k) - f xStar ≤
        ((6 * σ + 2) * (L3 : ℝ) * ‖x0 - xStar‖ ^ (3 : ℕ)) /
          ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  refine (acceleratedCubicRegularization_gap_sharp method hσ hf_conv k hk ht).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) L3.coe_nonneg) (by positivity)

/-- An a priori choice of the coefficient at a finite horizon suffices. -/
theorem acceleratedCubicRegularization_gap_of_horizon_sharp
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (hk : 1 ≤ k) (hσ : 1 ≤ σ)
    (hκ : (k : ℝ) * (k + 1) ≤ σ * CubicGrowth.modulus * (k + 2) ^ 2) :
    f (method k) - f xStar ≤
      ((6 * σ + 4 / 3) * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  apply acceleratedCubicRegularization_gap_sharp method hσ hf_conv k hk
  intro j _ hjk
  left
  have hj : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have h1 : ((j : ℝ) + 1) * (k + 2) ≤ k * ((j : ℝ) + 3) := by linarith
  have h2 : ((j : ℝ) + 2) * (k + 2) ≤ ((k : ℝ) + 1) * (j + 3) := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < ((k : ℝ) + 2) ^ 2 by positivity)
  linarith only [mul_le_mul h1 h2 (by positivity) (by positivity),
    mul_le_mul_of_nonneg_right hκ (sq_nonneg ((j : ℝ) + 3))]

/-- A weaker finite-horizon test using rational constants. -/
theorem acceleratedCubicRegularization_gap_of_horizon
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 σ)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (hk : 1 ≤ k) (hσ : 1 ≤ σ)
    (hκ : 2 * (k : ℝ) * (k + 1) ≤ σ * (k + 2) ^ 2) :
    f (method k) - f xStar ≤
      ((6 * σ + 2) * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  have hm : (k : ℝ) * (k + 1) ≤ σ * CubicGrowth.modulus * (k + 2) ^ 2 := by
    have hp : 0 ≤ σ := by linarith
    linarith only [hκ, mul_le_mul_of_nonneg_right CubicGrowth.half_le_modulus
      (show 0 ≤ σ * ((k:ℝ)+2)^2 by positivity)]
  refine (acceleratedCubicRegularization_gap_of_horizon_sharp method hf_conv k hk hσ hm).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) L3.coe_nonneg) (by positivity)

/-- The parameter choice of (4.2.46) gives (4.2.47) up to the third iterate
without any restriction on the geometry. -/
theorem acceleratedCubicRegularization_original_first_three
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0)
    (hf_conv : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
    f (method k) - f xStar ≤
      (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) / ((k : ℝ) * (k + 1) * (k + 2)) := by
  simpa only [show (6 : ℝ) * 1 + 2 = 8 by norm_num] using
    acceleratedCubicRegularization_gap_of_horizon (xStar := xStar) method hf_conv k hk
      le_rfl (by interval_cases k <;> norm_num)

/-- The original coefficient and rate also apply beyond k = 3 when the
motions of the estimating-function minimizers are short or outward. -/
theorem acceleratedCubicRegularization_original_of_motion
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0)
    (hf_conv : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 1 ≤ k)
    (hm : ∀ j, 3 ≤ j → j < k →
      2 * ‖method.v (j + 1) - method.v j‖ ≤ 3 * ‖method.v j - x0‖ ∨
      0 ≤ inner ℝ (method.v j - x0) (method.v (j + 1) - method.v j)) :
    f (method k) - f xStar ≤
      (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) / ((k : ℝ) * (k + 1) * (k + 2)) := by
  rw [← show (6 : ℝ) * 1 + 2 = 8 by norm_num]
  apply acceleratedCubicRegularization_gap_of_admissible method le_rfl hf_conv k hk
  intro j hj hjk
  rcases lt_or_ge j 3 with h | h
  · left
    interval_cases j <;> norm_num <;> linarith [CubicGrowth.half_le_modulus]
  · refine Or.inr ((hm j h hjk).imp_right fun hv => ?_)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hn := norm_add_sq_real (method.v j - x0) (method.v (j+1) - method.v j)
    rw [add_comm (method.v j-x0), sub_add_sub_cancel] at hn
    linarith only [hn,hv,sq_nonneg ‖method.v j-x0‖]

/-- Repaired all-iterate form of Nesterov 4.2.3 with C = 12 L₃. The
denominator and both cubic Newton steps agree with (4.2.46) and (4.2.47). -/
theorem acceleratedCubicRegularization_gap_le_inverse_cubic_rate
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 2)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hxStar : IsMinOn f Set.univ xStar)
    (k : ℕ) (hk : 1 ≤ k) :
    f (method k) - f xStar ≤
      (14 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) / ((k : ℝ) * (k + 1) * (k + 2)) := by
  let _ := hxStar
  simpa only [show (6 : ℝ) * 2 + 2 = 14 by norm_num] using
    acceleratedCubicRegularization_gap_of_horizon (xStar := xStar) method hf_conv k hk
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- For every trajectory with the exact coefficient (4.2.45), the first
four values satisfy a bound with numerator `(22/3) L₃`. -/
theorem acceleratedCubicRegularization_original_first_four
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    f (method k) - f xStar ≤ (22 / 3 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rw [← show (6 : ℝ) * 1 + 4 / 3 = 22 / 3 by norm_num]
  apply acceleratedCubicRegularization_gap_of_horizon_sharp method hf k hk le_rfl
  have ht := CubicGrowth.modulus_lower_rat
  interval_cases k <;> norm_num <;> linarith

/-- Beyond the fourth iterate, the sharper estimate can be applied also
to steps with a negative radial component, as long as either the previous
or the new radius is large compared with the step. -/
theorem acceleratedCubicRegularization_original_of_radius
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 1 ≤ k)
    (hm : ∀ j, 4 ≤ j → j < k →
      2 * ‖method.v (j + 1) - method.v j‖ ≤ 3 * ‖method.v j - x0‖ ∨
      ‖method.v (j + 1) - method.v j‖ ≤ ‖method.v (j + 1) - x0‖) :
    f (method k) - f xStar ≤ (22 / 3 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rw [← show (6 : ℝ) * 1 + 4 / 3 = 22 / 3 by norm_num]
  apply acceleratedCubicRegularization_gap_sharp method le_rfl hf k hk
  intro j hj hjk
  rcases lt_or_ge j 4 with h|h
  · left
    have ht := CubicGrowth.modulus_lower_rat
    interval_cases j <;> norm_num <;> linarith
  exact Or.inr (hm j h hjk)

/-- The product of the sharp modulus and the multiplier is exactly one. -/
theorem acceleratedCubicRegularization_unit_modulus :
    (1 + Real.sqrt 2 / 2) * CubicGrowth.modulus = 1 := by
  unfold CubicGrowth.modulus
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- With `C = (6+3√2) L₃` no condition on the horizon or on the
estimating-sequence minimizers is required. -/
theorem acceleratedCubicRegularization_uniform
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (method : AcceleratedCubicNewtonMethod f L3 x0 (1 + Real.sqrt 2 / 2))
    (hf : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 1 ≤ k) :
    f (method k) - f xStar ≤ ((22 / 3 + 3 * Real.sqrt 2) * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rw [← show (6:ℝ) * (1 + Real.sqrt 2/2) + 4/3 = 22/3 + 3 * Real.sqrt 2 by ring]
  apply acceleratedCubicRegularization_gap_of_horizon_sharp method hf k hk
    (by linarith [Real.sqrt_nonneg 2])
  rw [acceleratedCubicRegularization_unit_modulus]
  linarith [Nat.cast_nonneg (α := ℝ) k]


theorem AcceleratedCubicNewtonMethod.psi_diff {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) {k : ℕ} (hk : 1 ≤ k) (z : E) :
    m.psi k z - m.psi k (m.v k) =
      σ * (L3 : ℝ) * CubicGrowth.remainderAt x0 (m.v k) z := by
  have hm : IsMinOn (fun z => m.affinePart k z + σ * (L3 : ℝ) * ‖z - x0‖ ^ 3)
      Set.univ (m.v k) := by
    simpa only [show m.psi k = (fun z => m.affinePart k z + σ * (L3 : ℝ) * ‖z - x0‖ ^ 3)
      from funext (m.psi_apply k)] using m.psi_isMin hk
  rw [m.psi_apply, m.psi_apply, CubicGrowth.difference hm z, CubicGrowth.remainderAt,
    add_comm (m.v k - x0), sub_add_sub_cancel]

private theorem cubic_support_trial {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ)
    {k : ℕ} (hk : 1 ≤ k) (z : E) {β : ℝ} (hβ : 0 ≤ β)
    (ht : ((k : ℝ) + 1) * (k + 2) ≤ β * (k + 3)^2) :
    m.A (k+1) * f (m (k+1)) ≤
      m.A k * (f (m (k+1)) + inner ℝ (∇ f (m (k+1))) (m k - m (k+1))) +
      acceleratedCubicNewtonWeight k * (f (m (k+1)) +
        inner ℝ (∇ f (m (k+1))) (z - m (k+1))) +
      β * (L3 : ℝ) * ‖z - m.v k‖^3 := by
  let y := acceleratedCubicNewtonInterpolationPoint m m.v k
  have ha : 0 ≤ acceleratedCubicNewtonWeight k := by
    rw [acceleratedCubicNewtonWeight_def]
    positivity
  have hA : 0 ≤ m.A (k + 1) := by
    rw [acceleratedCubicRegularization_A_closed_form m _ (by omega)]
    positivity
  have hT : m (k + 1) ∈ argmin[Set.univ]
      (cubicRegularizationQuadraticApproximation f (2 * (L3 : ℝ)) y) :=
    ⟨Set.mem_univ _, m.x_succ_isMinOn hk⟩
  have hp := cubicRegularization_gradientPairing_ge_sqrt_mul_gradientNorm_rpow_threeHalves
    m.objective_mem le_rfl hT
  have hz (h : (L3 : ℝ) = 0) : ‖∇ f (m (k + 1))‖ = 0 := by
    have hh := cubic_step_radius_sq_lower_bound m.objective_mem le_rfl hT
    rw [h] at hh
    linarith [norm_nonneg (∇ f (m (k + 1)))]
  have h₁ := AcceleratedCubic.young ha hA hβ L3.coe_nonneg
    (norm_nonneg (∇ f (m (k+1)))) (norm_nonneg (z-m.v k)) hz (cubic_weight_condition m hk ht)
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le
    (abs_real_inner_le_norm (∇ f (m (k+1))) (z-m.v k))) ha
  have hincr : 0 ≤ β * (L3 : ℝ) * ‖z - m.v k‖^3 +
      m.A (k+1) * inner ℝ (∇ f (m (k+1))) (y - m (k+1)) +
      acceleratedCubicNewtonWeight k * inner ℝ (∇ f (m (k+1))) (z - m.v k) := by
    linarith! only [h₁, h₃, mul_le_mul_of_nonneg_left hp hA]
  have hpair := congrArg (fun z => inner ℝ (∇ f (m (k + 1))) z)
    (acceleratedCubicRegularization_interpolation_weight_identity m k hk)
  unfold y at hincr
  simp only [inner_sub_right, inner_add_right, inner_smul_right, m.A_succ k hk]
    at hpair hincr ⊢
  linarith only [hpair, hincr]

/-- A comparison at any point, keeping the cost of the gradient term
and the actual cubic remainder separate. -/
theorem AcceleratedCubicNewtonMethod.trial {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (hf : ConvexOn ℝ Set.univ f)
    {k : ℕ} (hk : 1 ≤ k) (z : E) {β : ℝ} (hβ : 0 ≤ β)
    (ht : ((k : ℝ) + 1) * (k + 2) ≤ β * (k + 3)^2) :
    m.A (k+1) * f (m (k+1)) + m.psi k (m.v k) +
        σ * (L3 : ℝ) * CubicGrowth.remainderAt x0 (m.v k) z ≤
      m.A k * f (m k) + m.psi (k+1) z + β * (L3 : ℝ) * ‖z - m.v k‖^3 := by
  have ht' := cubic_support_trial m hk z hβ ht
  have hK : 0 ≤ m.A k := by
    rw [acceleratedCubicRegularization_A_closed_form m k hk]
    positivity
  have hconv := mul_le_mul_of_nonneg_left
    (acceleratedCubicRegularization_support_at_next_iterate m hf k (m k)) hK
  rw [m.psi_succ hk, ← m.psi_diff hk z]
  linarith only [ht', hconv]

private theorem cubic_terminal_step {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (hk : 1 ≤ k) (z : E)
    {c : ℝ} (hc : 1 ≤ c)
    (ht : ((k : ℝ) + 1) * (k + 2) ≤ c * σ * CubicGrowth.modulus * (k + 3)^2)
    (ih : m.A k * f (m k) ≤ m.psi k (m.v k)) :
    m.A (k + 1) * f (m (k + 1)) ≤ m.psi (k + 1) z +
      (c-1) * (m.psi k z - m.psi k (m.v k)) := by
  have hσ' : 0 ≤ σ := by linarith
  have hc' : 0 ≤ c := by linarith
  have hi := m.trial hf hk z (mul_nonneg (mul_nonneg hc' hσ') CubicGrowth.modulus_pos.le) ht
  have hg := mul_le_mul_of_nonneg_left (CubicGrowth.modulus_lower x0 (m.v k) z)
    (show 0 ≤ c * σ * L3 by positivity)
  rw [m.psi_diff hk]
  linarith only [hi, hg, ih]

/-- For the terminal step the estimate only needs to hold at the solution.
The previous upper bound controls the cost of relaxing the weight test
there, by a factor `c`. -/
theorem acceleratedCubicRegularization_terminal
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 σ) (hσ : 1 ≤ σ)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ xStar)
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 ≤ c)
    (hi : ∀ j, 1 ≤ j → j < k → m.admissibleAt j)
    (ht : ((k : ℝ) + 1) * (k + 2) ≤ c * σ * CubicGrowth.modulus * (k + 3)^2) :
    f (m (k+1)) - f xStar ≤ (c * (6 * σ + 4 / 3) * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        (((k:ℝ)+1) * (k + 2) * (k + 3)) := by
  have hlo := cubic_lower m hσ hf k hk hi
  have hterm := cubic_terminal_step m hσ hf hk xStar hc ht hlo
  have ha : 0 ≤ m.A k := by rw [acceleratedCubicRegularization_A_closed_form m k hk]; positivity
  have hz' : m.A k * f xStar ≤ m.psi k (m.v k) :=
    (mul_le_mul_of_nonneg_left (hz (Set.mem_univ (m k))) ha).trans hlo
  have hup := acceleratedCubicRegularization_psi_upper_bound m hf k hk xStar
  have hup' := acceleratedCubicRegularization_psi_upper_bound m hf (k+1) (by omega) xStar
  rw [norm_sub_rev] at hup hup'
  have hd := mul_le_mul_of_nonneg_left
    (show m.psi k xStar - m.psi k (m.v k) ≤ (σ + 2/9) * L3 * ‖x0 - xStar‖^3 by
      linarith only [hup, hz']) (sub_nonneg.mpr hc)
  have he : m.A (k+1) = ((k:ℝ)+1) * (k + 2) * (k + 3) / 6 := by
    rw [acceleratedCubicRegularization_A_closed_form m (k+1) (by omega)]
    push_cast
    ring
  rw [he] at hup' hterm
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hd, hup', hterm]

/-- With the book's parameter and an actual minimizer the original bound
holds also at iteration five. -/
theorem acceleratedCubicRegularization_original_first_five
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ xStar)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 5) :
    f (m k) - f xStar ≤ (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rcases eq_or_lt_of_le hk' with rfl|h
  · have he := acceleratedCubicRegularization_terminal m le_rfl hf hz
      (show 1 ≤ 4 by decide) (show (1:ℝ) ≤ 12/11 by norm_num)
      (by
        intro j hj hj'
        left
        interval_cases j <;> norm_num <;> linarith [CubicGrowth.modulus_lower_rat])
      (by norm_num; linarith [CubicGrowth.modulus_lower_rat])
    norm_num at he ⊢
    exact he
  refine (acceleratedCubicRegularization_original_first_four m hf k hk (by omega)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) L3.coe_nonneg) (by positivity)

/-- The fifth estimate can have a deficit, controlled by the radius
of its own minimizer. -/
private theorem cubic_fifth {f : E → ℝ} {L3 : NNReal} {x0 : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0) (hf : ConvexOn ℝ Set.univ f) :
    m.A 5 * f (m 5) ≤ m.psi 5 (m.v 5) + 2/25 * L3 * ‖m.v 5 - x0‖^3 := by
  have h₄ := cubic_lower m le_rfl hf 4 (by decide) (by
    intro j hj hj'
    left
    interval_cases j <;> norm_num <;> linarith [CubicGrowth.modulus_lower_rat])
  have ht := m.trial hf (show 1 ≤ 4 by decide) (m.v 5)
    (show (0:ℝ) ≤ 30/49 by norm_num) (by norm_num)
  have hh := mul_le_mul_of_nonneg_left
    (CubicGrowth.charge_final_radius x0 (m.v 4) (m.v 5)) L3.coe_nonneg
  norm_num only [Nat.reduceAdd] at ht
  linarith only [h₄,ht,hh]

private theorem cubic_sixth {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0) (hf : ConvexOn ℝ Set.univ f)
    (hz : IsMinOn f Set.univ xStar) :
    m.A 6 * (f (m 6) - f xStar) ≤ 4/3 * L3 * ‖x0 - xStar‖^3 := by
  have h₅ := cubic_fifth m hf
  have h₆ := m.trial hf (show 1 ≤ 5 by decide) xStar
    (show (0:ℝ) ≤ 21/32 by norm_num) (by norm_num)
  norm_num only [Nat.reduceAdd] at h₆
  have hu := acceleratedCubicRegularization_psi_upper_bound m hf 5 (by decide) xStar
  have hv := acceleratedCubicRegularization_psi_upper_bound m hf 6 (by decide) xStar
  rw [norm_sub_rev] at hu hv
  rcases L3.coe_nonneg.eq_or_lt with h|h
  · rw [← h] at h₅ h₆ hv ⊢
    linarith only [h₅,h₆,hv]
  have hA : 0 ≤ m.A 5 := by
    rw [acceleratedCubicRegularization_A_closed_form m 5 (by decide)]
    positivity
  have hz' : m.A 5 * f xStar ≤ m.A 5 * f (m 5) :=
    mul_le_mul_of_nonneg_left (hz (Set.mem_univ _)) hA
  have hc : CubicGrowth.remainderAt x0 (m.v 5) xStar ≤
      11/9 * ‖xStar - x0‖^3 + 2/25 * ‖m.v 5 - x0‖^3 := by
    rw [norm_sub_rev xStar x0]
    apply (mul_le_mul_iff_right₀ h).mp
    linarith only [h₅, hu, hz', m.psi_diff (show 1 ≤ 5 by decide) xStar]
  have he := mul_le_mul_of_nonneg_left
    (CubicGrowth.charge_terminal x0 (m.v 5) xStar hc) h.le
  rw [norm_sub_rev xStar x0] at he
  linarith only [h₅,h₆,hv,he]

/-- The joint estimate at iterations five and six recovers (4.2.47)
at the original parameters with no condition on motion. -/
theorem acceleratedCubicRegularization_original_first_six
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ xStar)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 6) :
    f (m k) - f xStar ≤ (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rcases eq_or_lt_of_le hk' with rfl|h
  · have he := cubic_sixth m hf hz
    rw [acceleratedCubicRegularization_A_closed_form m 6 (by decide)] at he
    norm_num at he ⊢
    linarith only [he]
  exact acceleratedCubicRegularization_original_first_five m hf hz k hk (by omega)

namespace AcceleratedCubicNewtonMethod

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0 σ)

/-- Energy with respect to an arbitrary comparison point. -/
def energy (z : E) (k : ℕ) : ℝ :=
  m.A k * (f (m k) - f z) + σ * (L3 : ℝ) * CubicGrowth.remainderAt x0 (m.v k) z

private theorem v_start (hσ : 1 ≤ σ) (h : 0 < (L3 : ℝ)) : m.v 1 = x0 := by
  have he : m.psi 1 (m.v 1) ≤ m.psi 1 x0 := m.psi_isMin (k := 1) le_rfl (Set.mem_univ x0)
  rw [m.psi_one] at he
  simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero,
    add_le_iff_nonpos_right] at he
  by_contra hh
  exact (not_lt.mpr he) (mul_pos (mul_pos (zero_lt_one.trans_le hσ) h) (pow_pos (norm_sub_pos_iff.mpr hh) _))

private theorem initial_gradient (z w : E) :
    inner ℝ (∇ f (m 2)) (z - w) =
      -(σ * (L3 : ℝ) * ‖m.v 2 - x0‖ * inner ℝ (m.v 2 - x0) (z - w)) := by
  have h (v : E) := m.psi_diff (show 1 ≤ 2 by decide) v
  have he := m.psi_succ (show 1 ≤ 1 by decide)
  norm_num only [acceleratedCubicNewtonWeight_def] at he
  have hz := h z
  have hw := h w
  simp only [he, m.psi_one, CubicGrowth.remainderAt, inner_sub_right] at hz hw
  rw [inner_sub_right,inner_sub_right]
  linarith only [hz,hw]

/-- A joint estimate, paying for the first value with part of the second
step's gain. No optimality of the comparison point is required. -/
theorem energy_two (hσ : 1 ≤ σ) (hf : ConvexOn ℝ Set.univ f) (w : E) (hl : 0 < (L3 : ℝ)) :
    m.energy w 2 ≤ (σ+1/12) * (L3 : ℝ) * ‖w-x0‖^3 := by
  have hσ₀ : 0 < σ := zero_lt_one.trans_le hσ
  have hs₁ : 1 ≤ Real.sqrt σ := Real.one_le_sqrt.mpr hσ
  let z := (8/5 * Real.sqrt σ) • (m.v 2 - x0) + x0
  have h₁ : z - x0 = (8/5 * Real.sqrt σ) • (m.v 2 - x0) := add_sub_cancel_right _ _
  have hs := cubic_support_trial m (show 1 ≤ 1 by decide) z
    (show (0:ℝ) ≤ 3/8 by norm_num) (by norm_num)
  rw [m.v_start hσ hl,h₁,norm_smul,m.A_one,acceleratedCubicNewtonWeight_def] at hs
  have hA₂ := acceleratedCubicRegularization_A_closed_form m 2 (by decide)
  norm_num only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 8/5 * Real.sqrt σ by positivity)] at hA₂ hs
  rw [hA₂] at hs
  have ht (v : E) := acceleratedCubicRegularization_support_at_next_iterate m hf 1 v
  have hw := ht w
  have hx := ht (m 1)
  have hzw := m.initial_gradient z w
  rw [show z-w = (8/5 * Real.sqrt σ) • (m.v 2 - x0) - (w-x0) by rw [← h₁]; abel,
    inner_sub_right (𝕜 := ℝ) (m.v 2-x0),real_inner_smul_right,real_inner_self_eq_norm_sq] at hzw
  have hg := m.initial_gradient (m 1) w
  have hq := neg_le_of_abs_le (abs_real_inner_le_norm (m.v 2-x0) (m 1-w))
  have hu : inner ℝ (∇ f (m 2)) (m 1-w) ≤
      σ * (L3 : ℝ) * ‖m.v 2-x0‖^2 * ‖w-m 1‖ := by
    rw [hg,norm_sub_rev w]
    linarith only [mul_le_mul_of_nonneg_left hq
      (show 0 ≤ σ * (L3 : ℝ) * ‖m.v 2-x0‖ by positivity)]
  have hv : f (m 1)-f w + 3/10 * L3 * ‖w-x0‖^2 * ‖w-m 1‖ ≤
      231/500 * L3 * ‖w-x0‖^3 := by
    have ha := (abs_le.mp
      (HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le
        m.objective_mem x0 (m 1))).2
    have hh := m.objective_mem.toHessianLipschitzOn isOpen_univ convex_univ
    have he := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn hh m.x_one_isMinOn
    have hm : f (m 1) ≤ secondOrderTaylorModelAt f x0 (m 1) +
        (L3 : ℝ) / 6 * ‖m 1 - x0‖ ^ 3 := by linarith only [ha]
    obtain ⟨hb,hc⟩ := CubicComparison.trial_bounds hh hf he hm w
    have hd := norm_sub_le_norm_sub_add_norm_sub w x0 (m 1)
    rw [norm_sub_rev x0] at hd
    exact AcceleratedCubic.distance_tradeoff hl.le (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hd hb hc
  let X := m.energy w 2 - σ * (L3 : ℝ)*‖w-x0‖^3
  suffices X ≤ (L3 : ℝ)*‖w-x0‖^3/12 by unfold X at this; linarith only [this]
  have he : inner ℝ (∇ f (m 2)) (z-w) =
      inner ℝ (∇ f (m 2)) ((8/5 * Real.sqrt σ) • (m.v 2-x0) - (w-x0)) := by
    rw [← h₁,sub_sub_sub_cancel_right]
  rw [← he] at hzw
  simp only [inner_sub_right, show 1+1 = (2:ℕ) by decide] at hzw hs hx hw hu
  unfold X energy
  rw [hA₂,CubicGrowth.remainderAt,
    show w - m.v 2 = (w-x0) - (m.v 2-x0) by abel,inner_sub_right,
    real_inner_self_eq_norm_sq,inner_sub_right]
  have hs₂ := mul_le_mul_of_nonneg_right hs₁
    (show 0 ≤ σ * (L3 : ℝ) * ‖m.v 2-x0‖^3 by positivity)
  have he₁ := congrArg (· * ((L3 : ℝ) * ‖m.v 2-x0‖^2 * ‖w-m 1‖)) (Real.sq_sqrt hσ₀.le)
  have he₂ := congrArg (· * ((L3 : ℝ) * ‖m.v 2-x0‖^3 * Real.sqrt σ)) (Real.sq_sqrt hσ₀.le)
  apply AcceleratedCubic.joint_start (t := ‖w-m 1‖) hl.le (norm_nonneg _)
    (show 0 ≤ Real.sqrt σ * ‖m.v 2-x0‖ by positivity)
  · linarith only [hs,hzw,hw,hx,hv,hs₂,he₂]
  · linarith only [hs,hzw,hw,hu,hs₂,he₁,he₂]

end AcceleratedCubicNewtonMethod

namespace AcceleratedCubicNewtonMethod

open AcceleratedCubic
open AcceleratedCubic.RadialStep (weight loss)
open CubicGrowth (remainderAt)

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0)

/-- This estimate holds for all test points t, including those chosen using
the new minimizer. The comparison point z can be chosen independently. -/
theorem energy_trial (hf : ConvexOn ℝ Set.univ f) (z : E) {k : ℕ} (hk : 1 ≤ k) (t : E) :
    m.energy z (k+1) - m.energy z k ≤ (L3 : ℝ) *
      (remainderAt x0 (m.v (k+1)) t - remainderAt x0 (m.v k) t +
        weight k * ‖t - m.v k‖^3) := by
  have hn := m.trial hf hk t (show 0 ≤ weight k by unfold weight; positivity)
    (by unfold weight; rw [div_mul_cancel₀ _ (by positivity)])
  have hs := mul_le_mul_of_nonneg_left
    (acceleratedCubicRegularization_support_at_next_iterate m hf k z)
    (show 0 ≤ acceleratedCubicNewtonWeight k by rw [acceleratedCubicNewtonWeight_def]; positivity)
  have hc : m.psi (k+1) z ≤ m.psi k z + acceleratedCubicNewtonWeight k * f z := by
    rw [m.psi_succ hk]
    exact add_le_add_right hs _
  have hu := m.psi_diff hk z
  have hv := m.psi_diff (show 1 ≤ k+1 by omega) z
  have hw := m.psi_diff (show 1 ≤ k+1 by omega) t
  simp only [energy,one_mul]
  rw [m.A_succ k hk] at hn ⊢
  linarith only [hn,hu,hv,hw,hc]

/-- A schedule of signed charges on the cubed radius is enough to
control the estimating sequence over the specified finite prefix. -/
theorem energy_of_tests (hf : ConvexOn ℝ Set.univ f) (z : E) (hl : 0 < (L3 : ℝ))
    {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℝ} (ha : a 2 = 0)
    (ht : ∀ j, 2 ≤ j → j < k → RadialStep (weight j) (a j) (a (j+1))) :
    m.energy z k ≤ 13/12*(L3 : ℝ)*‖z-x0‖^3 + (L3 : ℝ)*a k*‖m.v k-x0‖^3 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h := m.energy_two le_rfl hf z hl
    rw [ha]; linarith only [h]
  | succ n hn ih =>
    have hi := (ht n hn (by omega)).bound hl.le (by unfold weight; positivity)
      (m.energy_trial hf z (show 1 ≤ n by omega))
    linarith only [hi,ih (fun j hj hj' => ht j hj (by omega))]

private theorem terminal_inputs (hf : ConvexOn ℝ Set.univ f) (z : E)
    (hl : 0 < (L3 : ℝ)) {j : ℕ} (hj : 2 ≤ j) (hb : j ≤ 13) :
    m.energy z j ≤ 13/12*(L3 : ℝ)*‖z-x0‖^3 + (L3 : ℝ)*loss j*‖m.v j-x0‖^3 ∧
    m.A (j+1) * (f (m (j+1)) - f z) ≤
      m.A j * (f (m j) - f z) + (L3 : ℝ)*weight j*‖z-m.v j‖^3 := by
  refine ⟨m.energy_of_tests hf z hl hj rfl
    (fun i hi hi' => RadialStep.checked i hi (by omega)), ?_⟩
  have h := m.energy_trial hf z (show 1 ≤ j by omega) z
  simp only [energy,one_mul] at h
  linarith only [h]

private theorem error_nonneg (z : E) (hz : IsMinOn f Set.univ z)
    {j : ℕ} (hj : 1 ≤ j) : 0 ≤ m.A j * (f (m j) - f z) := by
  have hA := acceleratedCubicRegularization_A_closed_form m j hj
  exact mul_nonneg (by rw [hA]; positivity) (sub_nonneg.mpr (hz (Set.mem_univ _)))

private theorem short_prefix (hf : ConvexOn ℝ Set.univ f) (z : E) (hz : IsMinOn f Set.univ z)
    (hl : 0 < (L3 : ℝ)) {j : ℕ} (hj : 2 ≤ j) (hb : j ≤ 6) :
    m.A (j+1) * (f (m (j+1)) - f z) ≤ 4/3 * (L3 : ℝ)*‖z-x0‖^3 := by
  obtain ⟨he,ht⟩ := m.terminal_inputs hf z hl hj (by omega)
  obtain ⟨ha,hc⟩ := RadialStep.small j hj hb
  simp only [energy,one_mul] at he
  apply terminal_comparison hl (m.error_nonneg z hz (show 1 ≤ j by omega)) ha hc he ht
  intro r d R e hr hd hR hu hi hp h
  exact terminal_short hr hd hR hu hi hp (by linarith only [h])

private theorem long_prefix (hf : ConvexOn ℝ Set.univ f) (z : E) (hz : IsMinOn f Set.univ z)
    (hl : 0 < (L3 : ℝ)) {j : ℕ} (hj : 2 ≤ j) (hb : j ≤ 13) :
    m.A (j+1) * (f (m (j+1)) - f z) ≤ 7/3 * (L3 : ℝ)*‖z-x0‖^3 := by
  obtain ⟨he,ht⟩ := m.terminal_inputs hf z hl hj hb
  obtain ⟨ha,hc⟩ := RadialStep.long j hj hb
  simp only [energy,one_mul] at he
  apply terminal_comparison hl (m.error_nonneg z hz (show 1 ≤ j by omega)) ha hc he ht
  intro r d R e hr hd hR hu hi hp h
  exact terminal_long hr hd hR hu hi hp (by linarith only [h])

private theorem zero_error (hf : ConvexOn ℝ Set.univ f) (z : E) (hl : 0 = (L3 : ℝ))
    (k : ℕ) (hk : 1 ≤ k) : f (m k) ≤ f z := by
  cases k with
  | zero => omega
  | succ n =>
    by_cases hn : 1 ≤ n
    · have he : ∀ t, ∇ f (m (n+1)) = 0 → f (m (n+1)) ≤ f t := by
        intro t hg
        have h := acceleratedCubicRegularization_support_at_next_iterate m hf n t
        simpa [hg] using h
      apply he
      apply norm_eq_zero.mp
      have hh := cubic_step_radius_sq_lower_bound m.objective_mem le_rfl
        (show m (n+1) ∈ argmin[Set.univ] (cubicRegularizationQuadraticApproximation f
          (2 * (L3 : ℝ)) (acceleratedCubicNewtonInterpolationPoint m m.v n)) from
            ⟨Set.mem_univ _,m.x_succ_isMinOn hn⟩)
      rw [← hl] at hh
      linarith [norm_nonneg (∇ f (m (n+1)))]
    · have h := acceleratedCubicRegularization_original_first_four m hf (xStar := z) (n+1) hk
        (by omega)
      rw [← hl] at h
      simpa [sub_nonpos] using h

end AcceleratedCubicNewtonMethod

/-- At the printed parameters the bound holds through step seven.
The case of zero Hessian Lipschitz constant is included. -/
theorem acceleratedCubicRegularization_original_first_seven
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ xStar)
    (k : ℕ) (hk : 1 ≤ k) (h : k ≤ 7) :
    f (m k) - f xStar ≤ (8 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rcases eq_or_lt_of_le h with rfl|h'
  · rcases L3.coe_nonneg.eq_or_lt with hL|hL
    · exact (sub_nonpos.mpr (m.zero_error hf xStar hL 7 hk)).trans (by positivity)
    have he := m.short_prefix hf xStar hz hL (show 2 ≤ 6 by decide) le_rfl
    rw [acceleratedCubicRegularization_A_closed_form m _ (by decide),norm_sub_rev xStar] at he
    norm_num at he ⊢
    linarith only [he]
  exact acceleratedCubicRegularization_original_first_six m hf hz k hk (by omega)

/-- The larger numerator used for the two restart schedules is valid
through step fourteen with the unmodified estimating function. -/
theorem acceleratedCubicRegularization_original_restart_fourteen
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ xStar)
    (k : ℕ) (hk : 1 ≤ k) (h : k ≤ 14) :
    f (m k) - f xStar ≤ (14 * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  by_cases hk' : k ≤ 7
  · refine (acceleratedCubicRegularization_original_first_seven m hf hz k hk hk').trans ?_
    exact div_le_div_of_nonneg_right (by
      linarith only [show 0 ≤ (L3 : ℝ) * ‖x0 - xStar‖^3 by positivity]) (by positivity)
  rcases L3.coe_nonneg.eq_or_lt with hL|hL
  · exact (sub_nonpos.mpr (m.zero_error hf xStar hL k hk)).trans (by positivity)
  obtain _|j := k
  · omega
  have he := m.long_prefix hf xStar hz hL (show 2 ≤ j by omega) (by omega)
  rw [acceleratedCubicRegularization_A_closed_form m _ hk,norm_sub_rev xStar] at he
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [he]

namespace AcceleratedCubicNewtonMethod

open AcceleratedCubic
open AcceleratedCubic.RadialStep (weight)

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}

/-- The increment of the affine part gives the exact change of the radial
dual vector, paired with any difference of points. -/
theorem weighted_gradient (m : AcceleratedCubicNewtonMethod f L3 x0 σ)
    {j : ℕ} (hj : 1 ≤ j) (z t : E) :
    acceleratedCubicNewtonWeight j * inner ℝ (∇ f (m (j+1))) (z-t) =
      3*σ*(L3:ℝ)*(‖m.v j-x0‖ * inner ℝ (m.v j-x0) (z-t)
        - ‖m.v (j+1)-x0‖ * inner ℝ (m.v (j+1)-x0) (z-t)) := by
  have ha := m.psi_diff hj z
  have hb := m.psi_diff hj t
  have hc := m.psi_diff (Nat.succ_pos j) z
  have hd := m.psi_diff (Nat.succ_pos j) t
  rw [m.psi_succ hj] at hc hd
  simp only [CubicGrowth.remainderAt, inner_sub_right] at ha hb hc hd ⊢
  linarith only [ha,hb,hc,hd]

variable (m : AcceleratedCubicNewtonMethod f L3 x0)

private theorem axis_step (hf : ConvexOn ℝ Set.univ f) (hl : 0 < (L3:ℝ))
    {u w : E} (hu : ‖u‖ = 1) (hw : IsMinOn f Set.univ w)
    {R r q : ℝ} (hR : w-x0 = R • u)
    {j : ℕ} (hj : 1 ≤ j) (hr : 0 ≤ r)
    (hv : m.v j-x0 = r • u) (hv' : m.v (j+1)-x0 = q • u) :
    ∃ Z : ℝ, Line.Step j R ((f (m j)-f w)/(L3:ℝ)) ((f (m (j+1))-f w)/(L3:ℝ)) Z
      (inner ℝ u (m j-x0)) (inner ℝ u (m (j+1)-x0)) r q := by
  let a := acceleratedCubicNewtonWeight j
  let g := ∇ f (m (j+1))
  let X := f (m j)
  let Y := f (m (j+1))
  let V := Y + inner ℝ g (m j - m (j+1))
  have ha : 0 < a := by unfold a; rw [acceleratedCubicNewtonWeight_def]; positivity
  have hg (z : E) :
      a * inner ℝ g (z - m (j+1)) =
        (L3:ℝ)*Line.force r q * (inner ℝ u (z-x0) - inner ℝ u (m (j+1)-x0)) := by
    have hp := m.weighted_gradient hj z (m (j+1))
    rw [hv,hv',norm_smul,norm_smul,hu,Real.norm_of_nonneg hr,Real.norm_eq_abs,
      real_inner_smul_left,real_inner_smul_left] at hp
    rw [← inner_sub_right, sub_sub_sub_cancel_right, Line.force]
    unfold a g
    linarith only [hp]
  have hu' : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  refine ⟨(V - f w)/(L3:ℝ), Line.of_trial (A := m.A j) (B := m.A (j+1)) hl ha
    (acceleratedCubicRegularization_A_closed_form m j hj)
    (acceleratedCubicRegularization_A_closed_form m (j+1) (Nat.succ_pos j))
    (m.A_succ j hj).symm (hw (Set.mem_univ _))
    (acceleratedCubicRegularization_support_at_next_iterate m hf j (m j)) ?_ ?_ ?_⟩
  · exact (congrArg (a * ·) (add_sub_cancel_left Y (inner ℝ g (m j - m (j+1))))).trans (hg (m j))
  · have hh := hg w
    rw [hR,real_inner_smul_right,hu',mul_one] at hh
    rw [← hh,← mul_add]
    exact mul_le_mul_of_nonneg_left
      (acceleratedCubicRegularization_support_at_next_iterate m hf j w) ha.le
  · intro t
    let z := t • u + x0
    have hz : z-x0 = t • u := add_sub_cancel_right _ _
    have he : ‖z-m.v j‖ = |t-r| := by
      rw [← sub_sub_sub_cancel_right z (m.v j) x0,hz,hv,← sub_smul,norm_smul,hu,
        Real.norm_eq_abs,mul_one]
    have hh := hg z
    rw [hz,real_inner_smul_right,hu',mul_one] at hh
    have h := cubic_support_trial m hj z (show 0 ≤ weight j by unfold weight; positivity)
      (by unfold weight; rw [div_mul_cancel₀ _ (by positivity)])
    rw [he] at h
    rw [← hh]
    unfold a g
    linarith only [h]

end AcceleratedCubicNewtonMethod

namespace AcceleratedCubicNewtonMethod

open AcceleratedCubic

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0)

private theorem axis_start (hf : ConvexOn ℝ Set.univ f) (hl : 0 < (L3:ℝ))
    {u w : E} (hu : ‖u‖ = 1) (hw : w-x0 = ‖w-x0‖ • u)
    (h₁ : m 1-x0 = inner ℝ u (m 1-x0) • u) :
    Line.Safe 1 ‖w-x0‖ ((f (m 1)-f w)/(L3:ℝ)) (inner ℝ u (m 1-x0))
      (inner ℝ u (m.v 1-x0)) := by
  rw [m.v_start le_rfl hl, sub_self, inner_zero_right]
  apply Line.initial
  rcases le_or_gt (f (m 1)) (f w) with h|h
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hl.le)
  right
  have ha := (abs_le.mp (HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le
    m.objective_mem x0 (m 1))).2
  have hh := m.objective_mem.toHessianLipschitzOn isOpen_univ convex_univ
  have he := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn hh m.x_one_isMinOn
  have hm : f (m 1) ≤ secondOrderTaylorModelAt f x0 (m 1) +
      (L3 : ℝ) / 6 * ‖m 1 - x0‖ ^ 3 := by linarith only [ha]
  have hb := (sub_pos.mpr h).trans_le (CubicComparison.trial_bounds hh hf he hm w).1
  have hs : ‖m 1-x0‖ = |inner ℝ u (m 1-x0)| := by
    conv_lhs => rw [h₁, norm_smul,hu,mul_one,Real.norm_eq_abs]
  have ht : ‖w-m 1‖ = |‖w-x0‖ - inner ℝ u (m 1-x0)| := by
    conv_lhs =>
      rw [← sub_sub_sub_cancel_right w (m 1) x0, hw, h₁, ← sub_smul,
        norm_smul,hu,mul_one,Real.norm_eq_abs]
  rw [hs,ht] at hb
  exact Line.segment (norm_nonneg _) hb

/-- Only the first iterate and the sequence of estimating minimizers have
to be on the line. The remaining iterates enter through their projections. -/
theorem axis_safe (hf : ConvexOn ℝ Set.univ f) (hl : 0 < (L3:ℝ))
    {u w : E} (hu : ‖u‖ = 1) (hz : IsMinOn f Set.univ w) (hw : w-x0 = ‖w-x0‖ • u)
    (h₁ : m 1-x0 = inner ℝ u (m 1-x0) • u)
    {k : ℕ} (hk : 1 ≤ k)
    (hv : ∀ j, 1 ≤ j → j ≤ k → m.v j-x0 = inner ℝ u (m.v j-x0) • u) :
    Line.Safe k ‖w-x0‖ ((f (m k)-f w)/(L3:ℝ)) (inner ℝ u (m k-x0))
      (inner ℝ u (m.v k-x0)) := by
  induction k, hk using Nat.le_induction with
  | base => exact m.axis_start hf hl hu hw h₁
  | succ j hj ih =>
    have hs := ih (fun i hi hi' => hv i hi (by omega))
    obtain ⟨_,ht⟩ := m.axis_step hf hl hu hz hw hj hs.1
      (hv j hj (by omega)) (hv (j+1) (by omega) le_rfl)
    refine ht.preserve hj ?_ (norm_nonneg _) hs
    rintro rfl
    rw [m.v_start le_rfl hl, sub_self, inner_zero_right]

end AcceleratedCubicNewtonMethod

/-- The printed method and constant for a collinear prefix of any length. -/
theorem acceleratedCubicRegularization_original_on_line
    {f : E → ℝ} {L3 : NNReal} {x0 w u : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ w)
    (k : ℕ) (hk : 1 ≤ k)
    (hu : ‖u‖ = 1) (hw : w-x0 = ‖w-x0‖ • u)
    (h₁ : m 1-x0 = inner ℝ u (m 1-x0) • u)
    (hv : ∀ j, 1 ≤ j → j ≤ k → m.v j-x0 = inner ℝ u (m.v j-x0) • u) :
    f (m k) - f w ≤ (8 * (L3:ℝ) * ‖x0-w‖^3) / ((k:ℝ)*(k+1)*(k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf w hl k hk)).trans (by positivity)
  rcases hk.eq_or_lt with h|h
  · exact acceleratedCubicRegularization_original_first_seven m hf hz k hk (by omega)
  rw [norm_sub_rev x0]
  exact AcceleratedCubic.Line.end_rate h hl (norm_nonneg _) (m.axis_safe hf hl hu hz hw h₁ hk hv)

/-- Theorem 4.2.3 for any real Hilbert space of dimension one. No test of
the orbit or additional bound on the number of steps is required. -/
theorem acceleratedCubicRegularization_original_one_dimension
    {f : E → ℝ} {L3 : NNReal} {x0 w : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ w)
    (hd : Module.finrank ℝ E = 1) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f w ≤ (8 * (L3:ℝ) * ‖x0-w‖^3) / ((k:ℝ)*(k+1)*(k+2)) := by
  obtain ⟨u,hu,hw,ha⟩ := AcceleratedCubic.Line.orient hd (w-x0)
  exact acceleratedCubicRegularization_original_on_line m hf hz k hk hu hw
    (ha _) (fun j _ _ => ha _)


namespace AcceleratedCubicNewtonMethod

open AcceleratedCubic AcceleratedCubic.Consecutive

variable {f : E → ℝ} {L3 : NNReal} {x0 w : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0)

private theorem delta_eq (j : ℕ) :
    delta j = acceleratedCubicNewtonWeight j := by
  rw [acceleratedCubicNewtonWeight_def,delta]

private theorem quadratic_mix {j : ℕ} (hj : 1 ≤ j) (z : E) :
    delta j • (m.v j - ratio j • (acceleratedCubicNewtonInterpolationPoint m m.v j -
        m (j+1)) - z) =
      m.A j • (m (j+1)-m j) + delta j • (m (j+1)-z) := by
  have he : delta j * ratio j = m.A (j+1) := by
    rw [acceleratedCubicRegularization_A_closed_form m _ (Nat.succ_pos j),ratio,delta]
    push_cast
    ring
  have hp := acceleratedCubicRegularization_interpolation_weight_identity m j hj
  rw [smul_sub,smul_sub,smul_smul,he,smul_sub,hp,m.A_succ j hj,add_smul,smul_sub,smul_sub,
    delta_eq]
  abel

/-- Constant Hessian identifies the cubic step with an exact proximal
step. The parameter supplied to the algorithm can still be positive. -/
private def quadraticPath (hq : f ∈ C22[0]) (hz : IsMinOn f Set.univ w) (hl : 0 < (L3:ℝ)) :
    Consecutive.Path (normalized hq hz hl) x0 where
  x := m.x
  v := m.v
  u j := acceleratedCubicNewtonInterpolationPoint m m.v j - m (j+1)
  A := m.A
  a_one := m.A_one
  a_next j hj := by rw [delta_eq]; exact m.A_succ j hj
  v_one := m.v_start le_rfl hl
  initial := by
    have h := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn
      (m.objective_mem.toHessianLipschitzOn isOpen_univ convex_univ) m.x_one_isMinOn
    rw [show (L3:ℝ)/2 = 1/2 * (L3:ℝ) by ring] at h
    simpa only [show ∀ a : ℝ, 1/2*a = a/2 by intro a; ring] using scaled_step hq hz hl h
  gradient j hj := by
    have h := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn
      (m.objective_mem.toHessianLipschitzOn isOpen_univ convex_univ) (m.x_succ_isMinOn hj)
    rw [show 2*(L3:ℝ)/2 = 1*(L3:ℝ) by ring] at h
    simpa only [one_mul] using scaled_step hq hz hl h
  dual j hj := by
    apply ext_inner_right ℝ
    intro z
    change inner ℝ (delta j • (L3:ℝ)⁻¹ • ∇ f (m (j+1))) z = _
    rw [delta_eq,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      inner_sub_left,momentum,momentum,real_inner_smul_left,real_inner_smul_left]
    have h := m.weighted_gradient hj z 0
    rw [sub_zero] at h
    field_simp
    linarith only [h]
  mix j hj := m.quadratic_mix hj w

end AcceleratedCubicNewtonMethod

/-- The printed rate at every positive index, in any dimension,
for quadratic objectives with a minimizer. No lower curvature bound
and no agreement between the eigendirections and the initial point
are needed. -/
theorem acceleratedCubicRegularization_original_quadratic
    {f : E → ℝ} {L3 : NNReal} {x0 w : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ w)
    (hq : ∀ x y, hessian f x = hessian f y) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f w ≤ (8 * (L3:ℝ) * ‖x0-w‖^3) / ((k:ℝ)*(k+1)*(k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf w hl k hk)).trans (by positivity)
  have h := (m.quadraticPath (AcceleratedCubic.Consecutive.zero_variation m.contDiff hq) hz hl).rate_bound hk
  change m.A k * ((f (m k)-f w)/(L3:ℝ)) ≤ 4/3 * ‖x0-w‖^3 at h
  rw [acceleratedCubicRegularization_A_closed_form m k hk,← mul_div_assoc] at h
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [(div_le_iff₀ hl).mp h]

namespace AcceleratedCubicNewtonMethod

open AcceleratedCubic.Line

variable {f : E → ℝ} {L3 : NNReal} {x0 u : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0)

private theorem line_mix {j : ℕ} (hx : Along u (m j-x0)) (hv : Along u (m.v j-x0)) :
    Along u (acceleratedCubicNewtonInterpolationPoint m m.v j-x0) := by
  let a := (j:ℝ)/((j:ℝ)+3)
  let b := 3/((j:ℝ)+3)
  have he : a+b = 1 := by unfold a b; field_simp
  have h := (hx.scale a).add (hv.scale b)
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul] at h
  exact h

/-- A gradient field preserving the initial line also preserves the
cubic Newton iterates and all the estimating minimizers. -/
theorem line_preserved (hf : ConvexOn ℝ Set.univ f) (hl : 0 < (L3:ℝ))
    (h : Axis f x0 u) {j : ℕ} (hj : 1 ≤ j) :
    Along u (m j-x0) ∧ Along u (m.v j-x0) := by
  have hh := m.objective_mem.toHessianLipschitzOn isOpen_univ convex_univ
  induction j, hj using Nat.le_induction with
  | base =>
    have hi : Along u (x0-x0) := by rw [sub_self]; exact Along.zero _
    refine ⟨h.step m.contDiff hf hi (div_pos hl (by norm_num : (0:ℝ) < 2))
      (linearized_gradient_eq_neg_cubic_penalty_of_isMinOn hh m.x_one_isMinOn),?_⟩
    rw [m.v_start le_rfl hl]
    exact hi
  | succ k hk ih =>
    have hx := h.step m.contDiff hf (m.line_mix ih.1 ih.2)
      (div_pos (mul_pos (by norm_num : (0:ℝ) < 2) hl) (by norm_num : (0:ℝ) < 2))
      (linearized_gradient_eq_neg_cubic_penalty_of_isMinOn hh (m.x_succ_isMinOn hk))
    refine ⟨hx,?_⟩
    intro d hd
    have hg := m.weighted_gradient hk d 0
    rw [sub_zero,h.grad _ hx _ hd,ih.2 d hd,mul_zero,mul_zero,zero_sub,mul_one] at hg
    by_cases hv : m.v (k+1)-x0 = 0
    · rw [hv,inner_zero_left]
    have hp : 0 < 3*(L3:ℝ)*‖m.v (k+1)-x0‖ :=
      mul_pos (by positivity) (norm_pos_iff.mpr hv)
    apply (mul_right_inj' hp.ne').mp
    linarith only [hg]

theorem line_restart (hf : ConvexOn ℝ Set.univ f) (hl : 0 < (L3:ℝ))
    (h : Axis f x0 u) (j : ℕ) : Axis f (m j) u := by
  cases j with
  | zero => simpa only [m.x_zero] using h
  | succ j => exact h.move (m.line_preserved hf hl h (Nat.succ_pos j)).1

end AcceleratedCubicNewtonMethod

/-- It suffices that the gradient preserve one line through the start.
The chosen global solution need not lie on this line. -/
theorem acceleratedCubicRegularization_original_invariant_line
    {f : E → ℝ} {L3 : NNReal} {x0 w u : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ w)
    (ha : AcceleratedCubic.Line.Axis f x0 u) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f w ≤ (8 * (L3:ℝ) * ‖x0-w‖^3) / ((k:ℝ)*(k+1)*(k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf w hl k hk)).trans (by positivity)
  obtain ⟨z,v,hmin,he,hr,hv,hw,h⟩ :=
    ha.solution (m.contDiff.differentiable (by norm_num)) hf hz
  have hb := acceleratedCubicRegularization_original_on_line m hf hmin k hk hv hw
    ((h _ (m.line_preserved hf hl ha (show 1 ≤ 1 from le_rfl)).1).eq hv)
    (fun j hj _ => (h _ (m.line_preserved hf hl ha hj).2).eq hv)
  rw [he] at hb
  exact hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 3) (by positivity))
    (by positivity))

/-- A radial objective gives a preserved line from every initial point. -/
theorem acceleratedCubicRegularization_original_radial
    {f : E → ℝ} {L3 : NNReal} {x0 w c : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) (hz : IsMinOn f Set.univ w)
    (hr : ∀ x y : E, ‖x-c‖ = ‖y-c‖ → f x = f y) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f w ≤ (8 * (L3:ℝ) * ‖x0-w‖^3) / ((k:ℝ)*(k+1)*(k+2)) := by
  rcases subsingleton_or_nontrivial E with h|h
  · rw [h.elim (m k) w,sub_self]; positivity
  obtain ⟨u,hu⟩ := AcceleratedCubic.Line.Axis.radial
    (m.contDiff.differentiable (by norm_num)) x0 hr
  exact acceleratedCubicRegularization_original_invariant_line m hf hz hu k hk

namespace AcceleratedCubicNewtonMethod

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0 σ)

/-- Signed gain at step `j`. Both terms are available from the run. -/
def gain (j : ℕ) : ℝ :=
  AcceleratedCubic.balance (m.A (j+1)) (σ * L3) x0 (m.v j) (m.v (j+1))
    (acceleratedCubicNewtonInterpolationPoint m m.v j) (m (j+1)) (∇ f (m (j+1)))

/-- Total signed gain through iterate `k`. Only the sum is used. -/
def cumulativeGain (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k-1), m.gain (i+1)

theorem cumulativeGain_le (hσ : 0 ≤ σ) (hf : ConvexOn ℝ Set.univ f)
    {k : ℕ} (hk : 1 ≤ k) :
    m.cumulativeGain k ≤ m.psi k (m.v k) - m.A k * f (m k) := by
  apply AcceleratedCubic.balance_sum_le
    (fun j => m.psi j (m.v j) - m.A j * f (m j)) m.gain
    (sub_nonneg.mpr (acceleratedCubicRegularization_value_lower_one m hσ)) hk
  intro j hj _
  have ha : 0 ≤ m.A j := by
    rw [acceleratedCubicRegularization_A_closed_form m j hj]
    positivity
  exact AcceleratedCubic.balance_le ha (m.A_succ j hj)
    (acceleratedCubicRegularization_interpolation_weight_identity m j hj)
    (acceleratedCubicRegularization_support_at_next_iterate m hf j (m j))
    (congrFun (m.psi_succ hj) (m.v j)) (m.psi_diff (Nat.succ_pos j) (m.v j))

/-- A quantitative certificate for any comparator. It retains losses as well as
gains and does not assume that every local coefficient test succeeds. -/
theorem gap_with_gain (hσ : 0 ≤ σ) (hf : ConvexOn ℝ Set.univ f)
    {k : ℕ} (hk : 1 ≤ k) (z : E) :
    f (m k) - f z ≤
      ((6*σ + 4/3) * (L3 : ℝ) * ‖x0-z‖^3 - 6*m.cumulativeGain k) /
      ((k:ℝ) * (k+1) * (k+2)) := by
  have hu := acceleratedCubicRegularization_psi_upper_bound m hf k hk z
  rw [norm_sub_rev z x0] at hu
  exact AcceleratedCubic.gap_of_balance hk (acceleratedCubicRegularization_A_closed_form m k hk)
    (le_trans (m.psi_isMin hk (Set.mem_univ z)) hu) (m.cumulativeGain_le hσ hf hk)

/-- A check at a restart boundary. It uses the dimension, constancy of
the Hessian, an invariant line, algorithm parameter, horizon and recorded values. In particular no minimizer or optimal value
is needed to decide whether an observed block passes. -/
def blockTest (k : ℕ) : Prop :=
  (σ = 1 ∧ (k ≤ 14 ∨ Module.finrank ℝ E = 1 ∨ (∀ x y, hessian f x = hessian f y) ∨
    ∃ u, AcceleratedCubic.Line.Axis f x0 u)) ∨
  (0 ≤ σ ∧ 6*σ + 4/3 ≤ 14 ∧
    (0 ≤ m.cumulativeGain k ∨ m.A k * f (m k) ≤ m.psi k (m.v k) ∨
    (1 ≤ σ ∧ (k:ℝ) * (k+1) ≤ σ * CubicGrowth.modulus * (k+2)^2)))

/-- An unmodified estimating sequence passes every test on a line. -/
theorem blockTest_one_dimension (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hd : Module.finrank ℝ E = 1) (k : ℕ) : m.blockTest k :=
  Or.inl ⟨rfl, Or.inr (Or.inl hd)⟩

/-- Every quadratic block passes at the original parameter. -/
theorem blockTest_quadratic (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hq : ∀ x y, hessian f x = hessian f y) (k : ℕ) : m.blockTest k :=
  Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl hq))⟩

theorem blockTest_invariant_line (m : AcceleratedCubicNewtonMethod f L3 x0)
    {u : E} (h : AcceleratedCubic.Line.Axis f x0 u) (k : ℕ) : m.blockTest k :=
  Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨u,h⟩))⟩

theorem blockTest_flat (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hl : 0 = (L3:ℝ)) (k : ℕ) : m.blockTest k := by
  refine m.blockTest_quadratic (fun x y => ?_) k
  have he := HasLipschitzContinuousHessian.norm_sub_le m.objective_mem x y
  rw [← hl] at he
  simpa [sub_eq_zero] using he

/-- The horizon test holds uniformly starting at the improved parameter. -/
theorem blockTest_uniform (hlo : 1 + Real.sqrt 2 / 2 ≤ σ) (hhi : σ ≤ 19/9)
    (k : ℕ) : m.blockTest k := by
  have hs := Real.sqrt_nonneg 2
  refine Or.inr ⟨by linarith, by linarith, Or.inr (Or.inr ⟨by linarith, ?_⟩)⟩
  have h := mul_le_mul_of_nonneg_right hlo CubicGrowth.modulus_pos.le
  rw [acceleratedCubicRegularization_unit_modulus] at h
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ((k:ℝ)+2)), Nat.cast_nonneg (α := ℝ) k]

theorem blockTest_two (m : AcceleratedCubicNewtonMethod f L3 x0 2) (k : ℕ) :
    m.blockTest k := by
  apply m.blockTest_uniform _ (by norm_num)
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- A common one-block bound for fixed and varying restart schedules. -/
theorem gap_of_blockTest (hf : ConvexOn ℝ Set.univ f)
    {z : E} (hz : IsMinOn f Set.univ z)
    {k : ℕ} (hk : 1 ≤ k) (ht : m.blockTest k) :
    f (m k) - f z ≤ 14 * (L3 : ℝ) * ‖x0-z‖^3 /
      ((k:ℝ) * (k+1) * (k+2)) := by
  have hmul {b : ℝ} (hb : b ≤ 14) :
      b * (L3 : ℝ) * ‖x0-z‖^3 ≤ 14 * (L3 : ℝ) * ‖x0-z‖^3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb L3.coe_nonneg) (by positivity)
  rcases ht with ⟨rfl, hk'⟩ | ⟨hσ,hb,ht⟩
  · rcases hk' with hk'|hd|hq|⟨u,hu⟩
    · exact acceleratedCubicRegularization_original_restart_fourteen m hf hz k hk hk'
    · exact (acceleratedCubicRegularization_original_one_dimension m hf hz hd k hk).trans
        (div_le_div_of_nonneg_right (hmul (by norm_num)) (by positivity))
    · exact (acceleratedCubicRegularization_original_quadratic m hf hz hq k hk).trans
        (div_le_div_of_nonneg_right (hmul (by norm_num)) (by positivity))
    exact (acceleratedCubicRegularization_original_invariant_line m hf hz hu k hk).trans
      (div_le_div_of_nonneg_right (hmul (by norm_num)) (by positivity))
  refine le_trans (b := (6*σ + 4/3) * (L3 : ℝ) * ‖x0-z‖^3 /
      ((k:ℝ) * (k+1) * (k+2))) ?_
    (div_le_div_of_nonneg_right (hmul hb) (by positivity))
  rcases ht with hg|he|⟨h₁,hnum⟩
  · exact (m.gap_with_gain hσ hf hk z).trans (div_le_div_of_nonneg_right
      (sub_le_self _ (by positivity)) (by positivity))
  · have hu := acceleratedCubicRegularization_psi_upper_bound m hf k hk z
    rw [norm_sub_rev z x0] at hu
    have he' := AcceleratedCubic.gap_of_balance hk
      (acceleratedCubicRegularization_A_closed_form m k hk)
      (le_trans (m.psi_isMin hk (Set.mem_univ z)) hu) (sub_nonneg.mpr he)
    simpa using he'
  · exact acceleratedCubicRegularization_gap_of_horizon_sharp m hf k hk h₁ hnum

end AcceleratedCubicNewtonMethod

/-- The original numerator follows from a signed sum, allowing a deficit
of one ninth of the initial scaled cubic radius. The test `0 ≤ cumulativeGain`
is sufficient and can be checked without knowing the solution. -/
theorem acceleratedCubicRegularization_original_of_gain
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (hk : 1 ≤ k)
    (hg : -(L3 : ℝ) * ‖x0-xStar‖^3 / 9 ≤ m.cumulativeGain k) :
    f (m k) - f xStar ≤ (8 * (L3 : ℝ) * ‖x0-xStar‖^3) /
      ((k:ℝ) * (k+1) * (k+2)) := by
  apply (m.gap_with_gain zero_le_one hf hk xStar).trans
  exact div_le_div_of_nonneg_right (by linarith only [hg]) (by positivity)

namespace AcceleratedCubicNewtonMethod

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0 σ)

theorem energy_gain (hf : ConvexOn ℝ Set.univ f) (z : E)
    {j : ℕ} (hj : 1 ≤ j) :
    m.energy z (j+1) + m.gain j ≤ m.energy z j := by
  have ha : 0 ≤ m.A j := by
    rw [acceleratedCubicRegularization_A_closed_form m j hj]
    positivity
  have h := AcceleratedCubic.balance_le ha (m.A_succ j hj)
    (acceleratedCubicRegularization_interpolation_weight_identity m j hj)
    (acceleratedCubicRegularization_support_at_next_iterate m hf j (m j))
    (congrFun (m.psi_succ hj) (m.v j)) (m.psi_diff (Nat.succ_pos j) (m.v j))
  have hs := mul_le_mul_of_nonneg_left
    (acceleratedCubicRegularization_support_at_next_iterate m hf j z)
    (show 0 ≤ acceleratedCubicNewtonWeight j by rw [acceleratedCubicNewtonWeight_def]; positivity)
  have hc : m.psi (j+1) z ≤ m.psi j z + acceleratedCubicNewtonWeight j * f z := by
    rw [m.psi_succ hj]
    exact add_le_add_right hs _
  unfold energy gain
  rw [m.A_succ j hj] at h ⊢
  linarith only [h,hc,m.psi_diff hj z,m.psi_diff (Nat.succ_pos j) z]

theorem gain_nonneg (hσ : 1 ≤ σ) {j : ℕ} (hj : 1 ≤ j) (ht : m.admissibleAt j) :
    0 ≤ m.gain j := by
  have hi := cubic_increment m hσ hj ht
  have hd := m.psi_diff (Nat.succ_pos j) (m.v j)
  rw [m.psi_succ hj] at hd
  simp only [gain, AcceleratedCubic.balance, inner_sub_right] at hi hd ⊢
  linarith only [hi,hd]

/-- The first update is accounted for jointly with the initial value.
Only the signed gain at steps 2 through k-1 remains. -/
theorem energy_with_tail (hσ : 1 ≤ σ) (hf : ConvexOn ℝ Set.univ f)
    (z : E) (hl : 0 < (L3 : ℝ)) {k : ℕ} (hk : 2 ≤ k) :
    m.energy z k + (m.cumulativeGain k - m.gain 1) ≤
      (σ + 1/12) * (L3 : ℝ) * ‖z-x0‖^3 := by
  induction k, hk using Nat.le_induction with
  | base => simpa [cumulativeGain] using m.energy_two hσ hf z hl
  | succ n hn ih =>
    have he : m.cumulativeGain (n+1) = m.cumulativeGain n + m.gain n := by
      unfold cumulativeGain
      rw [show n+1-1 = n-1+1 by omega,Finset.sum_range_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [he]
    linarith only [ih,m.energy_gain hf z (show 1 ≤ n by omega)]

/-- A quantitative test starting at the second step. -/
theorem gap_with_tail (hσ : 1 ≤ σ) (hf : ConvexOn ℝ Set.univ f)
    (z : E) (hl : 0 < (L3 : ℝ)) {k : ℕ} (hk : 2 ≤ k) :
    f (m k) - f z ≤
      ((6*σ + 1/2) * (L3 : ℝ) * ‖x0-z‖^3 - 6*(m.cumulativeGain k - m.gain 1)) /
      ((k:ℝ)*(k+1)*(k+2)) := by
  have h := m.energy_with_tail hσ hf z hl hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd : 0 ≤ CubicGrowth.remainderAt x0 (m.v k) z :=
    le_trans (mul_nonneg CubicGrowth.modulus_pos.le (by positivity))
      (CubicGrowth.modulus_lower _ _ _)
  unfold energy at h
  rw [acceleratedCubicRegularization_A_closed_form m k (by omega), norm_sub_rev z x0] at h
  apply (le_div_iff₀ (by positivity)).mpr
  have hσ' := zero_le_one.trans hσ
  linarith only [h, show 0 ≤ σ * L3 * CubicGrowth.remainderAt x0 (m.v k) z by positivity]

theorem tail_nonneg_of_admissible (hσ : 1 ≤ σ)
    {k : ℕ} (hk : 2 ≤ k) (h : ∀ j, 2 ≤ j → j < k → m.admissibleAt j) :
    m.gain 1 ≤ m.cumulativeGain k := by
  induction k, hk using Nat.le_induction with
  | base => simp [cumulativeGain]
  | succ n hn ih =>
    have he : m.cumulativeGain (n+1) = m.cumulativeGain n + m.gain n := by
      unfold cumulativeGain
      rw [show n+1-1 = n-1+1 by omega,Finset.sum_range_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [he]
    exact (ih (fun j hj hj' => h j hj (by omega))).trans (le_add_of_nonneg_right
      (m.gain_nonneg hσ (by omega) (h n hn (by omega))))

end AcceleratedCubicNewtonMethod

/-- Even a negative sum of the gains after the first update is allowed. -/
theorem acceleratedCubicRegularization_original_of_tail
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (hk : 2 ≤ k)
    (hg : -(L3 : ℝ) * ‖x0-xStar‖^3 / 4 ≤ m.cumulativeGain k - m.gain 1) :
    f (m k) - f xStar ≤ (8 * (L3 : ℝ) * ‖x0-xStar‖^3) /
      ((k:ℝ) * (k+1) * (k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf xStar hl k (by omega))).trans (by positivity)
  apply (m.gap_with_tail le_rfl hf xStar hl hk).trans
  exact div_le_div_of_nonneg_right (by linarith only [hg]) (by positivity)

/-- The modified sequence has a better uniform constant from step two. -/
theorem acceleratedCubicRegularization_uniform_tail
    {f : E → ℝ} {L3 : NNReal} {x0 xStar : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0 (1 + Real.sqrt 2 / 2))
    (hf : ConvexOn ℝ Set.univ f) (k : ℕ) (hk : 2 ≤ k) :
    f (m k) - f xStar ≤ ((13 / 2 + 3 * Real.sqrt 2) * (L3 : ℝ) * ‖x0 - xStar‖ ^ 3) /
        ((k : ℝ) * (k + 1) * (k + 2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · have h := acceleratedCubicRegularization_uniform (xStar := xStar) m hf k (by omega)
    rw [← hl] at h ⊢
    simpa using h
  have hσ : 1 ≤ 1 + Real.sqrt 2/2 := by linarith [Real.sqrt_nonneg 2]
  have ht := m.tail_nonneg_of_admissible hσ hk (by
    intro j hj _
    left
    rw [acceleratedCubicRegularization_unit_modulus]
    linarith [Nat.cast_nonneg (α := ℝ) j])
  apply (m.gap_with_tail hσ hf xStar hl hk).trans
  exact div_le_div_of_nonneg_right (by linarith only [ht]) (by positivity)

namespace AcceleratedCubicNewtonMethod

open AcceleratedCubic
open RadialStep (weight)

variable {f : E → ℝ} {L3 : NNReal} {x0 : E}
variable (m : AcceleratedCubicNewtonMethod f L3 x0)

/-- Three tests using the estimating minimizers only, starting at index four. -/
def turns (k : ℕ) : Prop :=
  ∀ j, 4 ≤ j → j < k → Turn.Allowed x0 (m.v j) (m.v (j+1))

theorem dual_increment {j : ℕ} (hj : 1 ≤ j) :
    acceleratedCubicNewtonWeight j • ∇ f (m (j+1)) =
      (3*(L3:ℝ)) • (momentum x0 (m.v j) - momentum x0 (m.v (j+1))) := by
  apply ext_inner_right ℝ
  intro z
  rw [real_inner_smul_left,real_inner_smul_left,inner_sub_left,
      momentum,momentum,real_inner_smul_left,real_inner_smul_left]
  have h := m.weighted_gradient hj z 0
  rwa [sub_zero,mul_one] at h

/-- An a priori sufficient condition is nonnegative pairing of any
two supporting gradients. It also suffices to compare visited points. -/
theorem turns_of_pairwise (hl : 0 < (L3:ℝ)) {k : ℕ}
    (h : ∀ i j, 2 ≤ i → i < j → j ≤ k →
      0 ≤ inner ℝ (∇ f (m i)) (∇ f (m j))) : m.turns k := by
  intro j hj h'
  exact Turn.of_acute (m.v_start le_rfl hl) (show 0 < 3*(L3:ℝ) by positivity)
    (a := acceleratedCubicNewtonWeight) (g := fun i => ∇ f (m i))
    (fun i _ => by rw [acceleratedCubicNewtonWeight_def]; positivity)
    (fun _ hi => m.dual_increment hi) (fun i hi hi' => h _ _ hi (by omega) (by omega)) (by omega)

theorem energy_of_turns (hf : ConvexOn ℝ Set.univ f) (z : E) (hl : 0 < (L3 : ℝ))
    {k : ℕ} (hk : 2 ≤ k) (ht : m.turns k) :
    m.energy z k ≤ 13/12*(L3:ℝ)*‖z-x0‖^3 := by
  induction k, hk using Nat.le_induction with
  | base => linarith only [m.energy_two le_rfl hf z hl]
  | succ j hj ih =>
    have hs := Turn.after_start hl.le hj (fun h => ht j h (by omega))
      (m.energy_trial hf z (show 1 ≤ j by omega))
    exact (sub_nonpos.mp hs).trans (ih (fun i hi hi' => ht i hi (by omega)))

/-- The same condition proves the estimating function lower bound.
This retains the restart interface, including when the minimizer is unknown. -/
theorem estimate_of_turns (hf : ConvexOn ℝ Set.univ f) (hl : 0 < (L3:ℝ))
    {k : ℕ} (hk : 1 ≤ k) (ht : m.turns k) :
    m.A k * f (m k) ≤ m.psi k (m.v k) := by
  induction k, hk using Nat.le_induction with
  | base => exact acceleratedCubicRegularization_value_lower_one m zero_le_one
  | succ j hj ih =>
    have he := ih (fun i hi hi' => ht i hi (by omega))
    by_cases h : j = 1
    · subst j
      exact cubic_lower_step m le_rfl hf hj (Or.inr (Or.inr (by rw [m.v_start le_rfl hl]))) he
    apply sub_nonpos.mp
    apply Turn.after_start (o := x0) (v := m.v j) (w := m.v (j+1)) hl.le
      (show 2 ≤ j by omega) (fun h' => ht j h' (by omega))
    intro z
    have hn := m.trial hf hj z (Line.weight_bounds j).1
      (by unfold weight; rw [div_mul_cancel₀ _ (by positivity)])
    have hw := m.psi_diff (Nat.succ_pos j) z
    linarith only [hn,hw,he]

theorem blockTest_turns (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (ht : m.turns k) :
    m.blockTest k := by
  by_cases hk : k ≤ 14
  · exact Or.inl ⟨rfl,Or.inl hk⟩
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact m.blockTest_flat hl k
  exact Or.inr ⟨zero_le_one,by norm_num,Or.inr (Or.inl (m.estimate_of_turns hf hl (by omega) ht))⟩

end AcceleratedCubicNewtonMethod

/-- A better numerator for all positive horizons under the direction tests. -/
theorem acceleratedCubicRegularization_turns
    {f : E → ℝ} {L3 : NNReal} {x0 z : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (hk : 1 ≤ k) (ht : m.turns k) :
    f (m k) - f z ≤ ((13/2) * (L3:ℝ) * ‖x0-z‖^3) /
      ((k:ℝ)*(k+1)*(k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf z hl k (by omega))).trans (by positivity)
  rcases hk.eq_or_lt with rfl|hk
  · have hp := acceleratedCubicRegularization_psi_upper_bound m hf 1 le_rfl z
    rw [m.psi_one,m.A_one] at hp
    dsimp only at hp
    rw [norm_sub_rev z x0] at hp
    norm_num
    linarith only [hp, show 0 ≤ (L3:ℝ) * ‖x0-z‖^3 by positivity]
  have hh := m.energy_of_turns hf z hl hk ht
  unfold AcceleratedCubicNewtonMethod.energy at hh
  rw [acceleratedCubicRegularization_A_closed_form m k (by omega),norm_sub_rev z x0] at hh
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply (le_div_iff₀ (by positivity)).mpr
  have hd := AcceleratedCubic.Consecutive.remainder_nn x0 (m.v k) z
  linarith only [hh,mul_nonneg hl.le hd]

/-- Printed parameters, arbitrary comparison point and any finite horizon. -/
theorem acceleratedCubicRegularization_original_turns
    {f : E → ℝ} {L3 : NNReal} {x0 z : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f) {k : ℕ} (hk : 1 ≤ k) (ht : m.turns k) :
    f (m k) - f z ≤ (8 * (L3:ℝ) * ‖x0-z‖^3) /
      ((k:ℝ)*(k+1)*(k+2)) := by
  exact (acceleratedCubicRegularization_turns m hf hk ht).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) L3.coe_nonneg) (by positivity)) (by positivity))

/-- No trajectory conditions are needed for an objective whose gradients
have pairwise nonnegative inner products. -/
theorem acceleratedCubicRegularization_original_acute
    {f : E → ℝ} {L3 : NNReal} {x0 z : E}
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f)
    (ha : ∀ x y, 0 ≤ inner ℝ (∇ f x) (∇ f y)) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f z ≤ (8 * (L3:ℝ) * ‖x0-z‖^3) /
      ((k:ℝ)*(k+1)*(k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf z hl k hk)).trans (by positivity)
  exact acceleratedCubicRegularization_original_turns m hf hk
    (m.turns_of_pairwise hl (fun _ _ _ _ _ => ha _ _))

/-- An objective bounded above along a ray in every basis direction.
The values on the rays are sufficient even without checking derivatives. -/
theorem acceleratedCubicRegularization_original_rays
    {f : E → ℝ} {L3 : NNReal} {x0 z : E} {ι : Type*} [Fintype ι]
    (m : AcceleratedCubicNewtonMethod f L3 x0)
    (hf : ConvexOn ℝ Set.univ f)
    (e : OrthonormalBasis ι ℝ E) (h : ∀ i, ∃ y : E, ∃ b : ℝ,
      ∀ t : ℝ, 0 ≤ t → f (y+t • e i) ≤ b) (k : ℕ) (hk : 1 ≤ k) :
    f (m k) - f z ≤ (8 * (L3:ℝ) * ‖x0-z‖^3) /
      ((k:ℝ)*(k+1)*(k+2)) := by
  rcases L3.coe_nonneg.eq_or_lt with hl|hl
  · exact (sub_nonpos.mpr (m.zero_error hf z hl k hk)).trans (by positivity)
  apply acceleratedCubicRegularization_original_turns m hf hk
  apply m.turns_of_pairwise hl
  intro i j hi hij hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact AcceleratedCubic.Turn.acute_of_rays e h
    (acceleratedCubicRegularization_support_at_next_iterate m hf i)
    (acceleratedCubicRegularization_support_at_next_iterate m hf j)
