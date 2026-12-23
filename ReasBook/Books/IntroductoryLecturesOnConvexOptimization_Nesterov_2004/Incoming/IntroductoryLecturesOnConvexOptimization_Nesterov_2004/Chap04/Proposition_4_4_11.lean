/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Algorithm_4_4_1
import ReasLib.Optimization.Algorithms.Newton.ResidualEntry

/-!
# The gradient residual in (4.4.38) and the bound (4.4.39)

The residual map need only be continuously differentiable. We state the
accepted-step data of (4.4.17) directly, and give a bridge for the chapter's
bundled smooth-map version. Both yield the same model comparison.
-/

open scoped Gradient Manifold

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace ModifiedGaussNewtonProblem

/-- The regularized model of (4.4.17) with merit function the norm. -/
def model (p : ModifiedGaussNewtonProblem E) (x : E) (M : ℝ) (z : E) : ℝ :=
  ‖∇ p.objective x + hessian p.objective x (z - x)‖ + M / 2 * ‖z - x‖ ^ 2

/-- Only the accepted trial, its regularization, and the acceptance test are needed. -/
structure GradientMethod (p : ModifiedGaussNewtonProblem E) where
  x : ℕ → E
  initial : x 0 = p.x0
  M : ℕ → ℝ
  reg : ∀ k, M k ∈ Set.Ioc 0 (2 * (p.L : ℝ))
  optimal : ∀ k, IsMinOn (p.model (x k) (M k)) Set.univ (x (k+1))
  accepted : ∀ k, ‖∇ p.objective (x (k+1))‖ ≤ p.model (x k) (M k) (x (k+1))

/-- Projection from the general modified Gauss–Newton algorithm. -/
def gradientMethod (p : ModifiedGaussNewtonProblem E)
    {F : C^⊤⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), E⟯} (hF : (F : E → E) = ∇ p.objective)
    {L₀ : ℝ} (m : ModifiedGaussNewtonMethod F norm L₀ p.L p.x0) :
    p.GradientMethod where
  x := m
  initial := rfl
  M := m.regularization
  reg := m.regularization_mem_Ioc
  optimal k := by
    unfold model hessian
    rw [← hF]
    exact m.step_isMinOn k
  accepted k := by
    unfold model hessian
    rw [← hF]
    exact m.step_value_le_modelValue k

/-- The scaled residual used to detect entry into the quadratic regime. -/
def residual (p : ModifiedGaussNewtonProblem E) (x : E) : ℝ :=
  ((p.L : ℝ) / p.σ ^ 2) * ‖∇ p.objective x‖

namespace GradientMethod

variable {p : ModifiedGaussNewtonProblem E} (m : p.GradientMethod)

include m in
theorem positive : 0 < (p.L : ℝ) := by
  linarith [(m.reg 0).1, (m.reg 0).2]

theorem comparison (k : ℕ) (z : E) :
    ‖∇ p.objective (m.x (k+1))‖ ≤
      ‖∇ p.objective (m.x k) + hessian p.objective (m.x k) (z - m.x k)‖ +
        (p.L : ℝ) * ‖z - m.x k‖ ^ 2 := by
  refine ((m.accepted k).trans (isMinOn_univ_iff.mp (m.optimal k) z)).trans ?_
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (show m.M k / 2 ≤ p.L by linarith [(m.reg k).2]) (sq_nonneg _))

/-- Use the minimizer as trial point, including on the first step. -/
theorem solution_trial (k : ℕ) :
    ‖∇ p.objective (m.x (k+1))‖ ≤
      3 / 2 * (p.L : ℝ) * ‖m.x k - p.xStar‖ ^ 2 := by
  have ht := HasLipschitzContinuousHessian.gradient_deviation_le p.objective_mem (m.x k) p.xStar
  rw [p.xStar_isMin.gradient_eq_zero, zero_sub, sub_eq_add_neg, ← neg_add, norm_neg] at ht
  have hb := m.comparison k p.xStar
  rw [norm_sub_rev (m.x k)]
  linarith only [ht, hb]

/-- Interpolation between no move and a solution of the linearized system. -/
theorem damped_trial (k : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    p.residual (m.x (k+1)) ≤
      (1 - a) * p.residual (m.x k) + a ^ 2 * p.residual (m.x k) ^ 2 := by
  obtain ⟨d, hd, hn⟩ := NewtonComparison.solve p.sigma_pos p.objective_strongConvex
    p.objective_mem (m.x k) (∇ p.objective (m.x k))
  have hb := m.comparison k (m.x k - a • d)
  rw [sub_right_comm, sub_self, zero_sub, map_neg, map_smul, hd, ← sub_eq_add_neg,
    show ∇ p.objective (m.x k) - a • ∇ p.objective (m.x k) =
      (1 - a) • ∇ p.objective (m.x k) by rw [sub_smul, one_smul], norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg ha.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ha.2)] at hb
  have hσ := p.sigma_pos
  have hu := (le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hn :
    ‖d‖ * p.σ ≤ ‖∇ p.objective (m.x k)‖)
  refine (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (p.L : ℝ) / p.σ ^ 2 by positivity)).trans ?_
  have h2 := pow_le_pow_left₀ (mul_nonneg ha.1 (norm_nonneg d))
    (mul_le_mul_of_nonneg_left hu ha.1) 2
  unfold residual
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 p.L.coe_nonneg))
    (by positivity : 0 ≤ (p.L : ℝ) / p.σ ^ 2)).trans ?_
  apply le_of_eq
  field_simp

/-- The first residual is bounded solely in terms of the initial distance. -/
theorem first :
    p.residual (m.x 1) ≤ 3 / 2 * p.characteristicQuantity ^ 2 := by
  have hσ := p.sigma_pos
  have ht := m.solution_trial 0
  rw [m.initial] at ht
  refine (mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (p.L : ℝ) / p.σ ^ 2 by positivity)).trans ?_
  rw [characteristicQuantity_def, initialDistance_def]
  apply le_of_eq
  field_simp

/-- The residual estimate implies a true quadratic rate in the point norm. -/
theorem tail {k : ℕ} (hk : p.residual (m.x k) ≤ 1 / 2) :
    HasQuadraticConvergenceFrom m.x p.xStar k := by
  have hσ := p.sigma_pos
  have hL := m.positive
  have hg (j : ℕ) := NewtonComparison.error_le_grad
    p.objective_strongConvex p.objective_mem p.xStar_isMin (m.x j)
  have ht : Filter.Tendsto (fun j => p.residual (m.x j)) Filter.atTop (nhds 0) := by
    refine RegularizedResidual.tendsto_zero
      (fun _ => by unfold residual; positivity) (fun j => ?_) hk
    simpa using m.damped_trial j 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨3 / 2 * (p.L : ℝ) / p.σ, by positivity, ?_, Nat.zero_le k, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht' : Filter.Tendsto (fun j => (p.σ / p.L) * p.residual (m.x j))
        Filter.atTop (nhds 0) := by simpa using ht.const_mul (p.σ / p.L)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ => norm_nonneg _) (fun j => ?_)
    change ‖m.x j - p.xStar‖ ≤ p.σ / (p.L : ℝ) * p.residual (m.x j)
    refine ((le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hg j :
      ‖m.x j - p.xStar‖ * p.σ ≤ ‖∇ p.objective (m.x j)‖)).trans ?_
    unfold residual
    apply le_of_eq
    field_simp
  · intro j _
    rw [Nat.sub_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hσ]
    linarith only [hg (j + 1), m.solution_trial j]

/-- (4.4.39), with an explicit witness reaching the residual threshold. -/
theorem entry :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 6 * p.characteristicQuantity ^ 2 ∧
      p.residual (m.x k) ≤ 1 / 2 ∧ HasQuadraticConvergenceFrom m.x p.xStar k := by
  obtain ⟨k, hb, hk⟩ := RegularizedResidual.entry (q := fun j => p.residual (m.x j))
    (fun _ => by unfold residual; positivity) m.damped_trial
  exact ⟨k, by linarith only [hb, m.first], hk, m.tail hk⟩

end GradientMethod
end ModifiedGaussNewtonProblem

/-- Proposition 4.4.11 for the modified Gauss–Newton scheme (4.4.17)
applied to (4.4.38). -/
theorem modifiedGaussNewton_scheme_firstQuadraticConvergenceIndex_le_one_add_six_mul_characteristicQuantity_sq
    (problem : ModifiedGaussNewtonProblem E) (method : problem.GradientMethod)
    {N2 : ℕ} (hN2 : IsLeast {k : ℕ | HasQuadraticConvergenceFrom method.x problem.xStar k} N2) :
    (N2 : ℝ) ≤ 1 + 6 * problem.characteristicQuantity ^ 2 := by
  obtain ⟨k, hb, -, ht⟩ := method.entry
  exact le_trans (Nat.cast_le.mpr (hN2.2 ht)) hb
