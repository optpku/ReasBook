/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_6
import ReasLib.Optimization.Algorithms.RegularizedNewton.Decrement

universe u

#check (@_root_.RelaxedRegularizedNewtonIteration.HasCubicRegularizationRecurrenceHypotheses :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ {stepMap : ℝ → E → E} {L : ℝ},
      RelaxedRegularizedNewtonIteration stepMap L → (E → ℝ) → Prop)

#check (@_root_.RelaxedRegularizedNewtonIteration.HasCubicRegularizationHypotheses :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ {stepMap : ℝ → E → E} {L : ℝ},
      RelaxedRegularizedNewtonIteration stepMap L → (E → ℝ) → Prop)

#check (@_root_.cubicRegularizationDelta_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) (x : E), 0 ≤ L → 0 ≤ cubicRegularizationDelta f x L)

#check (@_root_.cubicRegularization_step_norm_le_lambda_mul_delta :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) (_ : 0 < hessianLeastEigenvalue f (method k)),
    ‖method (k + 1) - method k‖ ≤
      (hessianLeastEigenvalue f (method k) / L) * cubicRegularizationDelta f (method k) L)

#check (@_root_.cubicRegularization_lambda_succ_ge_one_sub_delta_mul :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) (_ : 0 < hessianLeastEigenvalue f (method k)),
    (1 - cubicRegularizationDelta f (method k) L) * hessianLeastEigenvalue f (method k) ≤
      hessianLeastEigenvalue f (method (k + 1)))

#check (@_root_.cubicRegularization_delta_step_le_fraction_of_quarter_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ) (_ : 0 < hessianLeastEigenvalue f (method k))
    (_ : cubicRegularizationDelta f (method k) L ≤ (1 / 4 : ℝ)),
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ))

#check (@_root_.cubicRegularization_bootstrap_invariant :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f),
    ∀ k : ℕ, 0 < hessianLeastEigenvalue f (method k) ∧ cubicRegularizationDelta f (method k) L ≤
      (1 / 4 : ℝ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Theorem_4_1_3_1.lean
For a relaxed cubic-regularized Newton trajectory, the decrement is the scaled gradient norm
`L ‖∇f(x_k)‖` divided by the square of the least Hessian eigenvalue. The initial quarter bound
and the step, lower Hessian, and successor gradient estimates propagate spectral positivity and
give fractional, quadratic, and linear decrement bounds. Geometric decay gives summability
and `∑ δ_k ≤ 3 δ₀ ≤ 1 - δ₀`. The extended hypotheses add the upper Hessian comparison used
in the subsequent spectral estimates.
-/
#check (@_root_.cubicRegularization_hessianLeastEigenvalue_pos :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ),
    0 < hessianLeastEigenvalue f (method k))

#check (@_root_.cubicRegularization_delta_step_le_fraction :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ),
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (3 / 2 : ℝ) * (cubicRegularizationDelta f (method k) L / (1 - cubicRegularizationDelta f (method k) L)) ^ (2 : ℕ))

#check (@_root_.cubicRegularization_delta_step_le_quadratic :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ),
    cubicRegularizationDelta f (method (k + 1)) L ≤
      (8 / 3 : ℝ) * (cubicRegularizationDelta f (method k) L) ^ (2 : ℕ))

#check (@_root_.cubicRegularization_delta_step_le_linear :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f)
    (k : ℕ),
    cubicRegularizationDelta f (method (k + 1)) L ≤ (2 / 3 : ℝ) * cubicRegularizationDelta f (method k) L)

#check (@_root_.cubicRegularization_delta_le_initial_mul_two_thirds_pow :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f),
    ∀ k : ℕ, cubicRegularizationDelta f (method k) L ≤
      cubicRegularizationDelta f (method 0) L * (2 / 3 : ℝ) ^ k)

#check (@_root_.cubicRegularization_delta_hasEventuallySuperlinearErrorBound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f),
    HasEventuallySuperlinearErrorBound (fun k : ℕ ↦ cubicRegularizationDelta f (method k) L) 0 (8 / 3 : ℝ) 0)

#check (@_root_.cubicRegularization_delta_seq_has_quadratic_rate :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f),
    ∃ c > 0, HasEventuallySuperlinearErrorBound (fun k : ℕ ↦ cubicRegularizationDelta f (method k) L) 0 c 0)

#check (@_root_.cubicRegularization_delta_seq_summable :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f),
    Summable (fun k : ℕ ↦ cubicRegularizationDelta f (method k) L))

#check (@_root_.tsum_cubicRegularization_delta_seq_le_one_sub_initial :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (L : ℝ) (f : E → ℝ) {stepMap : ℝ → E → E}
      (method : RelaxedRegularizedNewtonIteration stepMap L)
    (_ : method.HasCubicRegularizationRecurrenceHypotheses f),
    (∑' k, cubicRegularizationDelta f (method k) L) ≤ 1 - cubicRegularizationDelta f (method 0) L)
