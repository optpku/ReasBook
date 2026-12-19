/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_3_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Lemma_4_3_3
import ReasLib.Optimization.Algorithms.AcceleratedCubic.QuadraticEstimate
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_3_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_3_3

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open LinearMap (BilinForm)
open LinearMap.BilinForm
open scoped PrimalHilbert BInducedNorm CubicNewtonStepNotation Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! # Lower estimate for the optimal cubic Newton scheme, (4.3.4)

The gradient pairing uses the intrinsic Hilbert space and the actual trial
radius. The estimate is quadratic, so its growth at the minimizer is exact.
-/
namespace OptimalCubicNewtonMethod

/-- The accumulated cubic correction term `B_k` from the estimating-sequence lower bound. -/
def estimatingLowerBoundCorrection
    {B : BilinForm ℝ E} {Mf : NNRealˣ} {f : PrimalSpace B → ℝ}
    [Fact B.toQuadraticMap.PosDef]
    {x0 : PrimalSpace B} {sigma : ℝ}
    (method : OptimalCubicNewtonMethod B Mf f x0 sigma) :
    ℕ → ℝ :=
  fun k ↦
    (((1 - sigma ^ (2 : ℕ)) / 4 : ℝ) * ((Mf : ℝ) / sigma)) *
      Finset.sum (Finset.range k) fun i ↦
        method.A (i + 1) * (r[(method.step)] (method.y i)) ^ (3 : ℕ)

/-- The cubic correction term vanishes at the initial stage `k = 0`. -/
@[simp] theorem estimatingLowerBoundCorrection_zero
    {B : BilinForm ℝ E} {Mf : NNRealˣ} {f : PrimalSpace B → ℝ}
    [Fact B.toQuadraticMap.PosDef]
    {x0 : PrimalSpace B} {sigma : ℝ}
    (method : OptimalCubicNewtonMethod B Mf f x0 sigma) :
    method.estimatingLowerBoundCorrection 0 = 0 := by
  -- The defining finite sum is empty at `k = 0`.
  simp [estimatingLowerBoundCorrection]

/-- Helper for Lemma 4.3.4: the accumulated cubic correction gains exactly the new
stage-`k` cubic term when passing from `k` to `k + 1`. -/
@[simp] theorem estimatingLowerBoundCorrection_succ
    {B : BilinForm ℝ E} {Mf : NNRealˣ} {f : PrimalSpace B → ℝ}
    [Fact B.toQuadraticMap.PosDef]
    {x0 : PrimalSpace B} {sigma : ℝ}
    (method : OptimalCubicNewtonMethod B Mf f x0 sigma)
    (k : ℕ) :
    method.estimatingLowerBoundCorrection (k + 1) =
      method.estimatingLowerBoundCorrection k +
        (((1 - sigma ^ (2 : ℕ)) / 4 : ℝ) * method.M) *
          (method.A (k + 1) * (r[(method.step)] (method.y k)) ^ (3 : ℕ)) := by
  -- Expand the defining sum once and rewrite `method.M = (Mf : ℝ) / sigma`.
  unfold estimatingLowerBoundCorrection OptimalCubicNewtonMethod.M
  rw [Finset.sum_range_succ]
  ring

end OptimalCubicNewtonMethod

section

variable {B : BilinForm ℝ E} {Mf : NNRealˣ} {f : PrimalSpace B → ℝ}
  [Fact B.toQuadraticMap.PosDef]
  {x0 : PrimalSpace B} {sigma : ℝ}
  (method : OptimalCubicNewtonMethod B Mf f x0 sigma)

private lemma estimate_growth (k : ℕ) (z : PrimalSpace B) :
    method.psi k z = method.psi k (method.v k) + 1 / 2 * ‖z - method.v k‖ ^ 2 := by
  have hpsi : method.psi k = fun w =>
      method.affinePart k w + 1 / 2 * ‖w - x0‖ ^ 2 :=
    funext (method.psi_apply k)
  have hm := method.psi_isMin k
  rw [hpsi] at hm ⊢
  exact AcceleratedCubic.quadratic_growth hm z

private lemma interpolation (k : ℕ) :
    method.A (k + 1) • method.y k =
      method.A k • method.x k + method.a (k + 1) • method.v k := by
  have hp : 0 < method.A (k + 1) := by
    rw [method.A_succ]
    exact add_pos_of_nonneg_of_pos (method.A_nonneg k) (method.a_pos k)
  have he : method.A (k + 1) * (method.a (k + 1) / method.A (k + 1)) =
      method.a (k + 1) := mul_div_cancel₀ _ hp.ne'
  rw [method.y_eq, smul_add, smul_smul, smul_smul, mul_sub, mul_one, he,
    method.A_succ, add_sub_cancel_right]

private lemma pairing (hf : f ∈ C22[(Mf : NNReal)])
    (hres : ∀ k : ℕ, r[(method.step)] (method.y k) ≤ method.rho k) (k : ℕ) :
    1 / (method.M * method.rho k) * ‖∇ f (method (k + 1))‖ ^ 2 +
      (1 - sigma ^ 2) / 4 * method.M * r[(method.step)] (method.y k) ^ 3 ≤
        inner ℝ (∇ f (method (k + 1))) (method.y k - method (k + 1)) := by
  have hm : (Mf : ℝ) ≤ sigma * method.M := by
    unfold OptimalCubicNewtonMethod.M
    rw [mul_div_cancel₀ _ method.sigma_mem.1.ne']
  have hh := method.step.pairing_of_radius hf (method.y k) method.M_pos hm (hres k)
  change _ ≤ inner ℝ (∇ f (method.x (k + 1))) (method.y k - method.x (k + 1))
  rw [method.x_succ]
  exact hh

private lemma one_step (hf : f ∈ C22[(Mf : NNReal)])
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hres : ∀ k : ℕ, r[(method.step)] (method.y k) ≤ method.rho k)
    (k : ℕ)
    (ih : method.A k * f (method k) + method.estimatingLowerBoundCorrection k ≤
      method.psi k (method.v k)) :
    method.A (k + 1) * f (method (k + 1)) + method.estimatingLowerBoundCorrection (k + 1) ≤
      method.psi (k + 1) (method.v (k + 1)) := by
  have hdiff : DifferentiableWithinAt ℝ f Set.univ (method (k + 1)) :=
    ((hf.contDiff.contDiffAt (x := method (k + 1))).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hconv :
      f (method (k + 1)) +
        inner ℝ (∇ f (method (k + 1))) (method k - method (k + 1)) ≤ f (method k) := by
    simpa [gradientWithin, gradient, fderivWithin_univ] using!
      hf_conv.lower_tangent_plane (method (k + 1)) (by simp) hdiff (method k) (by simp)
  have hw : method.a (k + 1) ^ 2 = 2 * method.A (k + 1) / (method.M * method.rho k) := by
    rw [method.a_succ_sq k, method.A_succ]
  have ha := AcceleratedCubic.absorb (d := method.v (k + 1) - method.v k)
    (method.A_nonneg (k + 1)) hw (pairing method hf hres k)
  have hc := mul_le_mul_of_nonneg_left hconv (method.A_nonneg k)
  have hp := congrArg (fun z => inner ℝ (∇ f (method (k + 1))) z) (interpolation method k)
  rw [method.psi_succ, method.estimatingLowerBoundCorrection_succ]
  have hg := estimate_growth method k (method.v (k + 1))
  simp only [inner_sub_right, inner_smul_right, inner_add_right, method.A_succ k] at hp ha hc ⊢
  linarith only [ih, ha, hc, hg, hp]

/-- Lemma 4.3.4. The minimum of the estimate bounds the weighted objective
plus the accumulated cubic correction. -/
lemma optimalCubicNewtonMethod_accumulated_value_le_estimating_minimum
    (hf : f ∈ C22[(Mf : NNReal)])
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hresidual : ∀ k : ℕ, r[(method.step)] (method.y k) ≤ method.rho k)
    (k : ℕ) :
    method.A k * f (method k) + method.estimatingLowerBoundCorrection k ≤
      method.psi k (method.v k) := by
  induction k with
  | zero =>
    rw [method.A_zero, method.estimatingLowerBoundCorrection_zero, method.psi_zero]
    simp only [zero_mul, add_zero]
    positivity
  | succ k ih => exact one_step method hf hf_conv hresidual k ih

end
