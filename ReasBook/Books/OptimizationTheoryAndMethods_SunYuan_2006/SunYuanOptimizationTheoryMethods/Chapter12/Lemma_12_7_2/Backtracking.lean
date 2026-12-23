/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Curve

/-!
# A family of exact Powell–Yuan executions on a single feasible curve

A positive scalar iterate `x` moves by `-d` along the horizontal axis.
The quadratic model has Hessian `a I`. We verify the quadratic program,
the slope test, every backtracking trial and the boundedness hypotheses.
-/

noncomputable section

namespace AdaptivePowellYuan.Curve

open Example Set Filter
open scoped Gradient

def hess (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := a • 1

def model (a g : ℝ) : ReasLib.Optimization.WilsonHanPowellSubproblem 2 1 0 where
  B := hess a
  g := (axis g).ofLp
  Aeq := row
  ceq := 0
  Aineq := 0
  cineq := 0

theorem hess_apply (a : ℝ) (v : X) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (hess a) v = a • v := by
  change (Matrix.toLpLin 2 2) (hess a) v = _
  rw [Matrix.toLpLin_apply,hess,Matrix.smul_mulVec,Matrix.one_mulVec]
  rfl

theorem model_feasible (a g : ℝ) (v : X) :
    v.ofLp ∈ (model a g).feasibleSet ↔ v 1 = 0 := by
  simp [model,Matrix.mulVec,dotProduct,row,Fin.sum_univ_two,funext_iff]

theorem model_value (a g : ℝ) (v : Fin 2 → ℝ) :
    (model a g).objective v = g * v 0 + a/2 * ((v 0)^2 + (v 1)^2) := by
  simp [ReasLib.Optimization.WilsonHanPowellSubproblem.objective,model,hess,
    Matrix.smul_mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem solves {a g d : ℝ} (ha : 0 ≤ a) (hg : g = a*d) :
    (model a g).IsSolution (axis (-d)).ofLp := by
  refine ⟨(model_feasible a g _).mpr rfl,?_⟩
  intro v _
  change (model a g).objective _ ≤ (model a g).objective v
  rw [model_value,model_value,axis₀,axis₁,hg]
  linarith only [mul_nonneg ha (sq_nonneg (v 0 + d)),mul_nonneg ha (sq_nonneg (v 1))]

def line (f : Cost) (x d b : ℝ) := f.F x + 1/4 * b * (-(f.G x * d))

/-- Data sufficient to reconstruct a run. All failed trials are specified,
including their own trial penalties. The accepted trial stays feasible. -/
structure Trace (f : Cost) where
  x : ℕ → ℝ
  d : ℕ → ℝ
  a : ℕ → ℝ
  b : ℕ → ℕ → ℝ
  s : ℕ → ℕ → ℝ
  last : ℕ → ℕ
  xpos : ∀ k, 0 < x k
  xle : ∀ k, x k ≤ 2
  dpos : ∀ k, 0 < d k
  dle : ∀ k, d k ≤ 2
  alo : ∀ k, 1/2 ≤ a k
  ahi : ∀ k, a k ≤ 2
  grad : ∀ k, f.G (x k) = a k * d k
  bpos : ∀ k i, 0 < b k i
  spos : ∀ k i, 0 < s k i
  unit : ∀ k, b k 0 = 1
  next : ∀ k i, i < last k → LineSearch.backtrackingInterval (1/4) (1/2) (b k i) (b k (i+1))
  step : ∀ k, x (k+1) = x k - b k (last k) * d k
  accept : ∀ k, f.F (x (k+1)) ≤ line f (x k) (d k) (b k (last k))
  reject : ∀ k i, i < last k → line f (x k) (d k) (b k i) <
    merit f (x k) (d k) (b k i) (s k i) (b k i)

namespace Trace

variable {f : Cost} (u : Trace f)

theorem apos (k : ℕ) : 0 < u.a k := lt_of_lt_of_le (by norm_num) (u.alo k)

theorem accepted (k : ℕ) :
    goldsteinSufficientDecrease
      (merit f (u.x k) (u.d k) (u.b k (u.last k)) (u.s k (u.last k)))
      (-(f.G (u.x k) * u.d k)) (1/4) (u.b k (u.last k)) := by
  have hx := (u.xpos (k+1)).le
  rw [u.step] at hx
  rw [goldsteinSufficientDecrease,merit_zero f (u.xpos k).le,merit_flat f hx,← u.step]
  exact u.accept k

theorem rejected (k i : ℕ) (hi : i < u.last k) :
    ¬ goldsteinSufficientDecrease (merit f (u.x k) (u.d k) (u.b k i) (u.s k i))
      (-(f.G (u.x k) * u.d k)) (1/4) (u.b k i) := by
  rw [goldsteinSufficientDecrease,merit_zero f (u.xpos k).le,not_le]
  exact u.reject k i hi

def run : SmoothExactPenaltyMethod 2 1 where
  beta₁ := 1/4
  beta₂ := 1/2
  μ := 1/4
  tolerance := 0
  initialPoint := axis (u.x 1)
  initialSigma := u.s 0 (u.last 0)
  initialHessianApproximation := hess (u.a 1)
  iterate k := axis (u.x k)
  searchDirection k := axis (-u.d k)
  acceptedInnerIndex := u.last
  beta := u.b
  sigmaStart k := u.s (k-1) (u.last (k-1))
  sigma := u.s
  phi k i := merit f (u.x k) (u.d k) (u.b k i) (u.s k i)
  phiDerivAtZero k _ := -(f.G (u.x k) * u.d k)
  phiHasDerivAtZero k _ := merit_deriv f (u.xpos k) _ _ _
  sqpSubproblem k := model (u.a k) (f.G (u.x k))
  sigmaCondition _ _ _ := True
  hessianApproximation k := hess (u.a k)
  hessianUpdateRule k _ B' := B' = hess (u.a (k+1))
  beta₁_mem := by constructor <;> norm_num
  beta₂_mem := by constructor <;> norm_num
  mu_mem := by constructor <;> norm_num
  initialSigma_pos := u.spos _ _
  tolerance_nonneg := le_rfl
  iterate_one := rfl
  sigmaStart_one := rfl
  hessianApproximation_one := rfl
  direction_solution k _ := solves (u.apos k).le (u.grad k)
  stop_or_step k _ := by
    right
    refine ⟨⟨u.unit k,trivial,u.accepted k,fun i hi => ⟨trivial,u.rejected k i hi⟩,u.next k⟩,
      ?_,rfl,rfl⟩
    rw [powellYuanTrialPoint_eq,move,← u.step]
  constraintValue _ := 0
  constraintJacobian := jac
  sqpSubproblem_mem_iff k v := by
    rw [model_feasible,jac_axis (u.xpos k).le,neg_zero,adjoint_zero]

theorem live : InfiniteRun u.run := by
  intro k _ h
  change ‖axis (-u.d k)‖ ≤ 0 at h
  have h0 := congrArg (fun v : X => v 0) (norm_le_zero_iff.mp h)
  change -u.d k = 0 at h0
  exact (u.dpos k).ne' (neg_eq_zero.mp h0)

theorem source_x (k : ℕ) : u.run.sourceIterate k = axis (u.x k) :=
  u.run.sourceIterate_eq_iterate_of_no_terminatedAt (u.live.through k)

theorem source_d (k : ℕ) : u.run.sourceSearchDirection k = axis (-u.d k) :=
  u.run.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt (u.live.through k)

theorem source_B (k : ℕ) :
    u.run.sourceHessianOperator k = u.a k • ContinuousLinearMap.id ℝ X := by
  rw [u.run.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (u.live.through k)]
  exact ContinuousLinearMap.ext (hess_apply _)

theorem linked : IsSmoothExactPenaltyMethodFor (q f) u.run := by
  refine ⟨plus,inverse f,?_,fun k => (feasible_axis f (u.xpos k).le).symm,?_,?_,combine_eq f⟩
  · intro k v
    change (model (u.a k) (f.G (u.x k))).objective v.ofLp = sqpSubproblemObjective
      (∇ (q f).objective (axis (u.x k)))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (hess (u.a k))) v
    rw [model_value,(grad_obj f _).gradient,sqpSubproblemObjective,hess_apply,
      inner_smul_right,dot,dot,axis₀,axis₁,axis₀]
    ring
  · exact fun k i a => (path_eq f (u.xpos k).le (u.bpos k i) (u.d k) (u.s k i) a).symm
  · intro k i s
    change True ↔ _
    rw [true_iff,satisfiesSmoothExactPenaltySlopeCondition]
    simp only [PowellYuanMethod.hessianOperator,run,hess_apply,feasible_axis f (u.xpos k).le,
      inner_smul_right,real_inner_self_eq_norm_sq,axis_norm_sq,norm_zero,u.grad k]
    constructor <;> linarith only [mul_nonneg (u.apos k).le (sq_nonneg (u.d k))]

theorem regular : Regular (q f) u.run := by
  refine ⟨u.linked,?_,?_,?_,full_rank f,⟨1/2,by norm_num,?_⟩⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨2,?_⟩
    rintro _ ⟨k,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,u.source_x]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [axis_norm_sq]
    exact pow_le_pow_left₀ (u.xpos _).le (u.xle k) _
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨2,?_⟩
    rintro _ ⟨k,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,u.source_d]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [axis_norm_sq,neg_sq]
    exact pow_le_pow_left₀ (u.dpos _).le (u.dle k) _
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X →L[ℝ] X)]
    refine ⟨2,?_⟩
    rintro _ ⟨k,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,u.source_B,norm_smul,ContinuousLinearMap.norm_id,
      mul_one,Real.norm_eq_abs,abs_of_pos (u.apos k)]
    exact u.ahi k
  · intro k _ v _
    rw [u.source_B,smul_apply,ContinuousLinearMap.id_apply,
      inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (u.alo k) (sq_nonneg _)

theorem norm_axis {x : ℝ} (hx : 0 ≤ x) : ‖axis x‖ = x := by
  exact (sq_eq_sq₀ (norm_nonneg _) hx).mp (axis_norm_sq x)

theorem iterate_tends (hx : Tendsto u.x atTop (nhds 0)) :
    Tendsto u.run.sourceIterate atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [u.source_x,norm_axis (u.xpos _).le] using hx

end Trace
end AdaptivePowellYuan.Curve
