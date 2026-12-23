/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Interior

/-! # An inexact step of Algorithm 7.3.9 need not have quadratic convergence

Take the identity residual, any fixed contraction factor in (0,1), and
accept a constant fraction of the full Gauss–Newton step. The ratio is
one at every iteration and the Cauchy fraction can be arbitrarily high.
-/

open Filter Matrix
open scoped LeastSquares Topology RealInnerProductSpace

noncomputable section

namespace InexactLM

abbrev V := EuclideanSpace ℝ (Fin 1)

def residual : V → V := id

abbrev f := nonlinearLeastSquaresObjective residual
abbrev J := residualJacobianMatrix residual

theorem smooth : ContDiff ℝ 2 residual := contDiff_id

theorem feq (x : V) : f x = 1/2 * ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [f, nonlinearLeastSquaresObjective, residual]
  rfl

theorem bounded (x : V) : Bornology.IsBounded (initialSublevelSet f x) := by
  apply (Metric.isBounded_closedBall (x := (0 : V)) (r := ‖x‖)).subset
  intro z hz
  rw [mem_initialSublevelSet, feq, feq] at hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_sq_le_sq (by linarith only [hz]) (norm_nonneg _)

theorem jac (x : V) : J x = 1 := by
  simp [J, residualJacobianMatrix, residual]
  exact (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.toMatrix_self

theorem corr : S[residual]((0 : V)) = 0 := by
  simp [leastSquaresCorrectionMatrix, residual]

theorem positive : (G[residual]((0 : V))).PosDef := by
  rw [leastSquaresHessianMatrix, corr, add_zero]
  change ((J 0).transpose * J 0).PosDef
  rw [jac, transpose_one, one_mul]
  exact PosDef.one

theorem grad_norm (x : V) : trustRegionLevenbergMarquardtGradientNorm residual J x = ‖x‖ := by
  rw [trustRegionLevenbergMarquardtGradientNorm, trustRegionLevenbergMarquardtGradient, jac]
  simp [residual]

abbrev sub (x : V) := leastSquaresTrustRegionSubproblem (J x) (residual x) 2 (by norm_num)

theorem quad (x v : V) : (sub x).quadraticModel v = f (x+v) := by
  rw [feq, norm_add_sq_real, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
    TrustRegionSubproblem.quadraticModel, sub, jac]
  simp [leastSquaresTrustRegionSubproblem, trustRegionLevenbergMarquardtGradient,
    residual]
  rw [← real_inner_self_eq_norm_sq v, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  ring

theorem pred (x v : V) : (sub x).predictedReduction v = 1/2*‖x‖^2 - 1/2*‖x+v‖^2 := by
  rw [TrustRegionSubproblem.predictedReduction, quad, quad, add_zero, feq, feq]

structure Factor where
  q : ℝ
  pos : 0 < q
  small : q < 1

namespace Factor

variable (t : Factor)

def X (k : ℕ) : V := !₂[t.q^k]

def step (k : ℕ) : V := (t.q-1) • t.X k

theorem update (k : ℕ) : t.X (k+1) = t.X k + t.step k := by
  ext i
  fin_cases i
  simp [X,step,pow_succ]
  ring

theorem size (k : ℕ) : ‖t.X k‖ = t.q^k := by
  have h : ‖t.X k‖^2 = (t.q^k)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [X]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg t.pos.le _)).mp h

theorem interior (k : ℕ) : ‖t.step k‖ < 2 := by
  rw [step, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr t.small), t.size]
  have hq := t.pos
  have hb := pow_le_one₀ hq.le t.small.le (n := k)
  nlinarith only [hb,mul_pos hq (pow_pos hq k)]

theorem reduction (k : ℕ) :
    (sub (t.X k)).predictedReduction (t.step k) = (1-t.q^2)*(1/2*‖t.X k‖^2) := by
  rw [pred, ← t.update, t.size, t.size, pow_succ]
  ring

theorem fraction : 0 < 1-t.q^2 := by nlinarith only [t.pos,t.small]

theorem approx (k : ℕ) :
    (sub (t.X k)).isApproximateSolution (1-t.q^2) (t.step k) := by
  refine ⟨?_, Or.inr ?_⟩
  · rw [TrustRegionSubproblem.feasibleSet, Metric.mem_closedBall, dist_zero_right]
    exact (t.interior k).le
  · rw [TrustRegionSubproblem.hasFractionCauchyDecrease, t.reduction, pred]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) t.fraction.le

theorem ratio (k : ℕ) : (sub (t.X k)).reductionRatio (t.X k) f (t.step k) = 1 := by
  have hp : 0 < (sub (t.X k)).predictedReduction (t.step k) := by
    rw [t.reduction, t.size]
    have hq := t.pos
    exact mul_pos t.fraction (by positivity)
  rw [TrustRegionSubproblem.reductionRatio, TrustRegionSubproblem.actualReduction,
    TrustRegionSubproblem.predictedReduction, quad, quad, add_zero]
  rw [TrustRegionSubproblem.predictedReduction, quad, quad, add_zero] at hp
  exact div_self hp.ne'


def run : TrustRegionLevenbergMarquardtAlgorithm residual J :=
  make residual t.X t.step (1-t.q^2) ⟨t.fraction, sub_le_self _ (sq_nonneg _)⟩
    t.approx (fun k => le_of_le_of_eq (by norm_num) (t.ratio k).symm) t.interior t.update

theorem active (k : ℕ) : t.run.activeAt k := by
  change 0 < trustRegionLevenbergMarquardtGradientNorm residual J (t.X k)
  rw [grad_norm,t.size]
  exact pow_pos t.pos _

theorem stopping : t.run.IsExactStoppingRun :=
  ⟨rfl, fun k h => (not_lt_of_ge h (t.active k)).elim⟩

theorem converges : Tendsto t.run.x atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [show t.run.x = t.X from rfl, t.size]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one t.pos.le t.small

theorem linear_rate (k : ℕ) : ‖t.run.x (k+1)‖ = t.q*‖t.run.x k‖ := by
  change ‖t.X (k+1)‖ = t.q*‖t.X k‖
  rw [t.size,t.size,pow_succ']

theorem failure : ¬HasQuadraticConvergenceTo t.run.x 0 := by
  apply not_quadratic t.pos _ t.linear_rate
  intro k
  change 0 < ‖t.X k‖
  rw [t.size]
  exact pow_pos t.pos _

end Factor

/-- A strict fraction, however close to one, does not repair Exercise
7.4. Every hypothesis on the objective holds, even zero residual. -/
theorem counterexample {β : ℝ} (hb : 0 < β) (hlt : β < 1) :
    ∃ r : TrustRegionLevenbergMarquardtAlgorithm residual J, r.β₂ = β ∧
      r.IsExactStoppingRun ∧ (∀ k, r.activeAt k) ∧
      ContDiff ℝ 2 (nonlinearLeastSquaresObjective residual) ∧
      Bornology.IsBounded (initialSublevelSet f r.x0) ∧
      residual 0 = 0 ∧ (G[residual]((0 : V))).PosDef ∧ S[residual]((0 : V)) = 0 ∧
      Tendsto r.x atTop (𝓝 0) ∧ ¬HasQuadraticConvergenceTo r.x 0 := by
  let t : Factor := ⟨√(1-β), Real.sqrt_pos.2 (by linarith),
    (Real.sqrt_lt' zero_lt_one).mpr (by linarith)⟩
  refine ⟨t.run, ?_, t.stopping, t.active, smooth.nonlinearLeastSquaresObjective, bounded _,
    rfl, positive, corr, t.converges, t.failure⟩
  change 1-(√(1-β))^2=β
  rw [Real.sq_sqrt (by linarith)]
  ring

end InexactLM
