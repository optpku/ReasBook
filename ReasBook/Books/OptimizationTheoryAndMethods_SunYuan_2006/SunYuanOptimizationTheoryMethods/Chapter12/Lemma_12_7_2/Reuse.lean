/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Increase
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Example

/-!
# A run that must increase its penalty

Start the quadratic example off the constraint line. The incoming
penalty one fails the derivative test. Raising it to four allows
a unit trial, which restores feasibility. Subsequent trials keep
the value four and the iterates tend to the minimizer.
-/

noncomputable section

namespace AdaptivePowellYuan.Reuse

open Example Set Filter
open scoped Gradient

def v (k : ℕ) : ℝ := if k = 1 then 1 else 0
def x (k : ℕ) : X := !₂[t k,v k]
def d (k : ℕ) : X := !₂[-t k/2,-v k]

def model (k : ℕ) : ReasLib.Optimization.WilsonHanPowellSubproblem 2 1 0 where
  B := H
  g := (x k).ofLp
  Aeq := row
  ceq := fun _ => v k
  Aineq := 0
  cineq := 0

theorem feasible_iff (k : ℕ) (z : X) :
    z.ofLp ∈ (model k).feasibleSet ↔ z 1 = -v k := by
  simp [model,Matrix.mulVec,dotProduct,row,Fin.sum_univ_two,funext_iff,eq_neg_iff_add_eq_zero]

theorem model_value (k : ℕ) (z : Fin 2 → ℝ) :
    (model k).objective z =
      t k * z 0 + v k * z 1 + (z 0)^2 + (z 1)^2 := by
  simp [ReasLib.Optimization.WilsonHanPowellSubproblem.objective,model,H,Matrix.smul_mulVec,
    dotProduct,Fin.sum_univ_two,x]
  ring

theorem solves (k : ℕ) : (model k).IsSolution (d k).ofLp := by
  refine ⟨(feasible_iff k _).mpr rfl,?_⟩
  intro z hz
  have he : z 1 = -v k := (feasible_iff k (WithLp.toLp 2 z)).mp hz
  change (model k).objective _ ≤ (model k).objective z
  rw [model_value,model_value,he]
  simp [d]
  linarith only [sq_nonneg (z 0 + t k/2)]

def profile (k : ℕ) (a : ℝ) := value k a + 3/2 * (v k - a*v k)^2
def slope (k : ℕ) := -(t k)^2/2 - 3*(v k)^2

theorem profile_deriv (k : ℕ) : HasDerivAt (profile k) (slope k) 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_sub (v k)).pow 2
  convert! (value_deriv k).add (h.const_mul (3/2)) using 1
  unfold slope
  norm_num
  ring

theorem descent (k : ℕ) : goldsteinSufficientDecrease (profile k) (slope k) (1/4) 1 := by
  unfold goldsteinSufficientDecrease profile slope value
  linarith only [sq_nonneg (t k),sq_nonneg (v k)]

theorem next (k : ℕ) (hk : 1 ≤ k) :
    x (k+1) = powellYuanTrialPoint (x k) (d k) 1 := by
  rw [powellYuanTrialPoint_eq,one_smul]
  ext i
  fin_cases i <;> simp [x,d,v,t,pow_succ,show k ≠ 0 by omega]
  ring

theorem jac_eq (z : X) (k : ℕ) :
    ContinuousLinearMap.adjoint J z = -problem.constraintVector (x k) ↔ z 1 = -v k := by
  have he : ContinuousLinearMap.adjoint J z 0 = z 1 := by
    have hh := ContinuousLinearMap.adjoint_inner_left J (!₂[1] : V) z
    rw [dot] at hh
    simpa [J,PiLp.inner_apply] using hh
  constructor
  · intro h
    rw [← he,h]
    rfl
  intro h
  ext i
  fin_cases i
  exact he.trans h

def form (k : ℕ) := (t k)^2/2 + 2 * (v k)^2
def passes (k : ℕ) (s : ℝ) :=
  slope k ≤ -(1/2 * (form k + s * (v k)^2)) ∧
    -(1/2 * (form k + s * (v k)^2)) ≤ -(1/4 * s * (v k)^2)

theorem chosen (k : ℕ) : passes k 4 := by
  unfold passes form slope
  constructor <;> linarith only [sq_nonneg (t k),sq_nonneg (v k)]

def method : SmoothExactPenaltyMethod 2 1 where
  beta₁ := 1/4
  beta₂ := 1/2
  μ := 1/4
  tolerance := 0
  initialPoint := x 1
  initialSigma := 1
  initialHessianApproximation := H
  iterate := x
  searchDirection := d
  acceptedInnerIndex _ := 0
  beta _ _ := 1
  sigmaStart k := if k ≤ 1 then 1 else 4
  sigma _ _ := 4
  phi k _ := profile k
  phiDerivAtZero k _ := slope k
  phiHasDerivAtZero k _ := profile_deriv k
  sqpSubproblem := model
  sigmaCondition k _ := passes k
  hessianApproximation _ := H
  hessianUpdateRule _ B B' := B = B'
  beta₁_mem := by constructor <;> norm_num
  beta₂_mem := by constructor <;> norm_num
  mu_mem := by constructor <;> norm_num
  initialSigma_pos := zero_lt_one
  tolerance_nonneg := le_rfl
  iterate_one := rfl
  sigmaStart_one := rfl
  hessianApproximation_one := rfl
  direction_solution k _ := solves k
  stop_or_step k hk := Or.inr
    ⟨⟨rfl,chosen k,descent k,fun _ hi => by omega,fun _ hi => by omega⟩,next k hk,
      by simp [show ¬ k+1 ≤ 1 by omega],rfl⟩
  constraintValue k := problem.constraintVector (x k)
  constraintJacobian _ := J
  sqpSubproblem_mem_iff k z := (feasible_iff k z).trans (jac_eq z k).symm

theorem live : InfiniteRun method := by
  intro k _ h
  change ‖d k‖ ≤ 0 at h
  have h0 := congrArg (fun z : X => z 0) (norm_le_zero_iff.mp h)
  change -t k/2 = 0 at h0
  linarith [(t_bounds k).1]

theorem estimate_eq (z : X) :
    fletcherMultiplierEstimate1023 problem.objective (fun _ => row) z 0 = z 1 := by
  rw [fletcherMultiplierEstimate1023,grad]
  simp [Matrix.toEuclideanLin,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,row]

theorem path_eq (k : ℕ) (a : ℝ) :
    profile k (a*1) = smoothExactPenaltyTrialPath problem (fun _ => row) (x k) (d k) 1 4 a := by
  unfold smoothExactPenaltyTrialPath
  simp only [dotProduct,Fin.sum_univ_one,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
    estimate_eq,EqualityConstrainedProblem.constraintVector_apply,smul_eq_mul]
  simp [problem,profile,value,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,x,d]
  ring

theorem formulas (k : ℕ) :
    quadratic method k = (t k)^2/2 + 2 * (v k)^2 ∧ (residual method k)^2 = (v k)^2 := by
  unfold quadratic residual
  simp only [method,PowellYuanMethod.hessianOperator,act,dot]
  simp [d,x,problem,EuclideanSpace.real_norm_sq_eq]
  ring

theorem linked : IsSmoothExactPenaltyMethodFor problem method := by
  refine ⟨fun _ => row,pseudo,?_,fun _ => rfl,fun k _ a => path_eq k a,?_,combine⟩
  · intro k z
    change (model k).objective z.ofLp = sqpSubproblemObjective (∇ problem.objective (x k))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H) z
    rw [model_value,grad,sqpSubproblemObjective,act,inner_smul_right,dot,dot]
    simp [x]
    ring
  · intro k i s
    rw [satisfiesSmoothExactPenaltySlopeCondition]
    change passes k s ↔ slope k ≤ -(1/2 * (quadratic method k + s * (residual method k)^2)) ∧
      -(1/2 * (quadratic method k + s * (residual method k)^2)) ≤
        -(1/4 * s * (residual method k)^2)
    rw [(formulas k).1,(formulas k).2]
    rfl


theorem first_fails : ¬ incomingPasses method 1 0 := by
  unfold incomingPasses PowellYuanMethod.slopeTest unpenalized
  rw [(formulas 1).1,(formulas 1).2]
  norm_num [method,slope,t,v]

theorem rule : ReusePassing method 3 := by
  rw [reusePassing_iff]
  refine ⟨by norm_num,fun _ _ _ _ => show (0 : ℝ) < 4 by norm_num,fun k hk => ?_⟩
  by_cases h : k = 1
  · subst k
    exact Or.inr ⟨show (1 : ℝ) + 3 ≤ 4 by norm_num,0,le_rfl,first_fails⟩
  have hk1 := hk.1
  left
  intro i _
  change (4 : ℝ) = if k ≤ 1 then 1 else 4
  rw [if_neg (by omega)]

theorem vb (k : ℕ) : (v k)^2 ≤ 1 := by
  unfold v
  split <;> norm_num

theorem regular : Regular problem method := by
  refine ⟨linked,?_,?_,?_,rank,⟨1,by norm_num,?_⟩⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨2,?_⟩
    rintro _ ⟨k,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,
      method.sourceIterate_eq_iterate_of_no_terminatedAt (live.through k)]
    change ‖x k‖ ≤ 2
    apply le_of_sq_le_sq _ (by norm_num)
    simp [x,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    linarith only [vb k,pow_le_one₀ (t_bounds k).1.le (t_bounds k).2 (n := 2)]
  · rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨2,?_⟩
    rintro _ ⟨k,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,
      method.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt (live.through k)]
    change ‖d k‖ ≤ 2
    apply le_of_sq_le_sq _ (by norm_num)
    simp [d,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    linarith only [vb k,pow_le_one₀ (t_bounds k).1.le (t_bounds k).2 (n := 2)]
  · refine (Bornology.isBounded_singleton (x := method.hessianOperator 1)).subset ?_
    rintro _ ⟨k,rfl⟩
    rw [method.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (live.through k)]
    exact mem_singleton_iff.mpr rfl
  · intro k _ w _
    rw [method.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (live.through k)]
    change 1 * ‖w‖^2 ≤ inner ℝ w (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H w)
    rw [act,inner_smul_right,real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖w‖]

theorem successful_change :
    method.sigmaStart 1 < method.acceptedPenaltyParameter 1 ∧
    (∃ K, 1 ≤ K ∧ AllTrialsStable method K) ∧
    Tendsto (fun k => ‖method.sourceSearchDirection k‖) atTop (nhds 0) ∧
    ∀ z, GeneratedCluster method z → ∃ y, problem.IsKKTPoint z y :=
  ⟨show (1 : ℝ) < 4 by norm_num,convergence_of_reuse regular rule c2.1 c2.2⟩

end AdaptivePowellYuan.Reuse
