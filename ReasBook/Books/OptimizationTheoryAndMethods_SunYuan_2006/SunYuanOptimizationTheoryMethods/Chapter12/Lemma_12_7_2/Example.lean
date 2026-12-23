/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Adaptive
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import Mathlib.Tactic

/-!
# A run of Algorithm 12.7.1 with a free penalty

The objective is half the squared Euclidean norm on the plane and the
constraint is that the second coordinate vanish. With `B = 2I` and a
feasible nonzero start, every full step halves the first coordinate.
All trials are feasible, so the derivative test is independent of the
penalty, even though the equality Jacobian has full column rank.
-/

noncomputable section

namespace AdaptivePowellYuan.Example

open Set
open scoped Gradient

abbrev X := EuclideanSpace ℝ (Fin 2)
abbrev V := EuclideanSpace ℝ (Fin 1)

def e : X := !₂[0,1]
def axis (t : ℝ) : X := !₂[t,0]
def J : V →L[ℝ] X := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight e
def row : Matrix (Fin 1) (Fin 2) ℝ := fun _ => ![0,1]
def H : Matrix (Fin 2) (Fin 2) ℝ := (2:ℝ) • 1
def problem : EqualityConstrainedProblem 2 1 where
  objective x := ‖x‖^2/2
  constraint _ x := x 1

@[simp] theorem e₀ : e 0 = 0 := rfl
@[simp] theorem e₁ : e 1 = 1 := rfl
@[simp] theorem axis₀ (t : ℝ) : axis t 0 = t := rfl
@[simp] theorem axis₁ (t : ℝ) : axis t 1 = 0 := rfl

theorem dot (x y : X) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

@[simp] theorem axis_norm_sq (t : ℝ) : ‖axis t‖^2 = t^2 := by
  rw [← real_inner_self_eq_norm_sq,dot]
  simp [sq]

theorem adjoint_zero (v : X) : ContinuousLinearMap.adjoint J v = 0 ↔ v 1 = 0 := by
  constructor
  · intro h
    have hh := ContinuousLinearMap.adjoint_inner_left J (!₂[1] : V) v
    rw [h,inner_zero_left,dot] at hh
    simpa [J] using hh.symm
  · intro h
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right,dot]
    simp [J,h]

theorem grad (x : X) : ∇ problem.objective x = x :=
  (hasGradientAt_half_squared_norm_div_two x).gradient

theorem grad_c (x : X) : ∇ (fun y : X => y 1) x = e := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : InnerProductSpace.toDual ℝ X e = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
    ext y
    simp [dot]
  rw [he]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt

theorem matrix (x : X) : problem.constraintGradientMatrix x = row.transpose := by
  ext i j
  change ∇ (fun y : X => y 1) x i = row j i
  rw [grad_c]
  fin_cases i <;> rfl

theorem rank (x : X) :
    Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)) := by
  rw [matrix]
  intro a b h
  have hv := congrArg (fun u : X => u 1) h
  ext i
  fin_cases i
  change ((Matrix.toLpLin 2 2) row.transpose a).ofLp 1 =
    ((Matrix.toLpLin 2 2) row.transpose b).ofLp 1 at hv
  simpa [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,row] using hv

theorem pseudo : isConstraintJacobianPseudoInverseField problem.constraintVector (fun _ => row) := by
  intro x
  have he : constraintJacobian problem.constraintVector x = row.transpose := matrix x
  unfold isChosenPseudoInverseAt
  rw [he]
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [row,Matrix.mul_apply,Fin.sum_univ_two]

theorem combine (x : X) (y : V) : J y = problem.constraintGradientCombination x y := by
  simp only [EqualityConstrainedProblem.constraintGradientCombination, Fin.sum_univ_one]
  change (y 0) • e = (y 0) • ∇ (fun w : X => w 1) x
  rw [grad_c]

theorem act (x : X) : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H x = (2:ℝ) • x := by
  change (Matrix.toLpLin 2 2) H x = _
  rw [Matrix.toLpLin_apply, H, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

def sub (t : ℝ) : ReasLib.Optimization.WilsonHanPowellSubproblem 2 1 0 where
  B := H
  g := (axis t).ofLp
  Aeq := row
  ceq := 0
  Aineq := 0
  cineq := 0

theorem feasible (t : ℝ) (v : X) :
    v.ofLp ∈ (sub t).feasibleSet ↔ v 1 = 0 := by
  simp [sub,Matrix.mulVec,dotProduct,row,Fin.sum_univ_two,funext_iff]

theorem sub_value (t : ℝ) (v : Fin 2 → ℝ) :
    (sub t).objective v = t * v 0 + (v 0)^2 + (v 1)^2 := by
  simp [ReasLib.Optimization.WilsonHanPowellSubproblem.objective, sub, H, Matrix.smul_mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

theorem solution (t : ℝ) : (sub t).IsSolution (axis (-t/2)).ofLp := by
  refine ⟨(feasible t _).mpr rfl,?_⟩
  intro v _
  change (sub t).objective _ ≤ (sub t).objective v
  rw [sub_value,sub_value,axis₀,axis₁]
  linarith only [sq_nonneg (v 0 + t/2),sq_nonneg (v 1)]


def t (k : ℕ) : ℝ := (1/2)^k
def value (k : ℕ) (a : ℝ) : ℝ := (t k - a * t k / 2)^2/2

theorem value_deriv (k : ℕ) : HasDerivAt (value k) (-(t k)^2/2) 0 := by
  unfold value
  have h := (((((hasDerivAt_id' (0:ℝ)).mul_const (t k)).div_const 2).const_sub (t k)).pow 2).div_const 2
  convert! h using 1
  norm_num
  ring

theorem value_le (k : ℕ) : goldsteinSufficientDecrease (value k) (-(t k)^2/2) (1/4) 1 := by
  unfold goldsteinSufficientDecrease value
  linarith only [sq_nonneg (t k)]

theorem update (k : ℕ) :
    axis (t (k+1)) = powellYuanTrialPoint (axis (t k)) (axis (-t k/2)) 1 := by
  rw [powellYuanTrialPoint_eq,one_smul]
  ext i
  fin_cases i <;> simp [t,pow_succ]
  ring

def run (r : ℕ → ℝ) (hp : 0 < r 0) : SmoothExactPenaltyMethod 2 1 where
  beta₁ := 1/4
  beta₂ := 1/2
  μ := 1/4
  tolerance := 0
  initialPoint := axis (t 1)
  initialSigma := r 0
  initialHessianApproximation := H
  iterate k := axis (t k)
  searchDirection k := axis (-t k/2)
  acceptedInnerIndex _ := 0
  beta _ _ := 1
  sigmaStart k := r (k-1)
  sigma k _ := r k
  phi k _ := value k
  phiDerivAtZero k _ := -(t k)^2/2
  phiHasDerivAtZero k _ := value_deriv k
  sqpSubproblem k := sub (t k)
  sigmaCondition _ _ _ := True
  hessianApproximation _ := H
  hessianUpdateRule _ B B' := B = B'
  beta₁_mem := by constructor <;> norm_num
  beta₂_mem := by constructor <;> norm_num
  mu_mem := by constructor <;> norm_num
  initialSigma_pos := hp
  tolerance_nonneg := le_rfl
  iterate_one := rfl
  sigmaStart_one := rfl
  hessianApproximation_one := rfl
  direction_solution k _ := solution (t k)
  stop_or_step k _ := Or.inr
    ⟨⟨rfl,trivial,value_le k,fun _ hi => by omega,fun _ hi => by omega⟩,update k,rfl,rfl⟩
  constraintValue _ := 0
  constraintJacobian _ := J
  sqpSubproblem_mem_iff k v := by rw [feasible,neg_zero,adjoint_zero]

variable (r : ℕ → ℝ) (hp : 0 < r 0)

theorem active : InfiniteRun (run r hp) := by
  intro k _ h
  change ‖axis (-t k/2)‖ ≤ 0 at h
  have hnorm := norm_le_zero_iff.mp h
  have h0 := congrArg (fun v : X => v 0) hnorm
  change -t k/2 = 0 at h0
  have ht : 0 < t k := by unfold t; positivity
  linarith

@[simp] theorem residual (a : ℝ) : problem.constraintVector (axis a) = 0 := by
  ext i
  rfl

theorem axis_add (x a : ℝ) :
    axis x + (a*1) • axis (-x/2) = axis (x - a*x/2) := by
  ext i
  fin_cases i <;> simp
  ring

theorem path (x a s : ℝ) :
    smoothExactPenaltyTrialPath problem (fun _ => row) (axis x) (axis (-x/2)) 1 s a =
      (x - a*x/2)^2/2 := by
  unfold smoothExactPenaltyTrialPath
  simp only [axis_add,residual]
  simp [problem]

theorem linked : IsSmoothExactPenaltyMethodFor problem (run r hp) := by
  refine ⟨fun _ => row,pseudo,?_,fun _ => (residual _).symm,?_,?_,combine⟩
  · intro k v
    change (sub (t k)).objective v.ofLp = sqpSubproblemObjective
      (∇ problem.objective (axis (t k))) (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H) v
    rw [sub_value,grad,sqpSubproblemObjective,act,inner_smul_right,dot,dot,axis₀,axis₁]
    ring
  · intro k i a
    change value k (a*1) = smoothExactPenaltyTrialPath problem (fun _ => row)
      (axis (t k)) (axis (-t k/2)) 1 (r k) a
    rw [path,mul_one]
    rfl
  · intro k i s
    change True ↔ _
    rw [true_iff,satisfiesSmoothExactPenaltySlopeCondition]
    simp only [PowellYuanMethod.hessianOperator,run,act,residual,inner_smul_right,
      real_inner_self_eq_norm_sq,axis_norm_sq,norm_zero]
    constructor <;> linarith only [sq_nonneg (t k)]


theorem t_bounds (k : ℕ) : 0 < t k ∧ t k ≤ 1 := by
  unfold t
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem bounded_axis {f : ℕ → X} (g : ℕ → ℝ) (hf : ∀ k, f k = axis (g k))
    (hg : ∀ k, |g k| ≤ 1) : Bornology.IsBounded (range f) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
  refine ⟨1,?_⟩
  rintro _ ⟨k,rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right,hf]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [axis_norm_sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hg k) _

theorem regular : Regular problem (run r hp) := by
  have ha := active r hp
  refine ⟨linked r hp,?_,?_,?_,rank,⟨1,by norm_num,?_⟩⟩
  · apply bounded_axis t
    · intro k
      rw [(run r hp).sourceIterate_eq_iterate_of_no_terminatedAt (ha.through k)]
      rfl
    · intro k
      rw [abs_of_pos (t_bounds k).1]
      exact (t_bounds k).2
  · apply bounded_axis (fun k => -t k/2)
    · intro k
      rw [(run r hp).sourceSearchDirection_eq_searchDirection_of_no_terminatedAt (ha.through k)]
      rfl
    · intro k
      rw [abs_le]
      constructor <;> linarith [(t_bounds k).1,(t_bounds k).2]
  · refine (Bornology.isBounded_singleton (x := (run r hp).hessianOperator 1)).subset ?_
    rintro _ ⟨k,rfl⟩
    rw [(run r hp).sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (ha.through k)]
    exact mem_singleton_iff.mpr rfl
  · intro k _ v _
    rw [(run r hp).sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt (ha.through k)]
    change 1 * ‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H v)
    rw [act,inner_smul_right,real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖v‖]

theorem c2 : ContDiff ℝ 2 problem.objective ∧ ∀ i, ContDiff ℝ 2 (problem.constraint i) := by
  constructor
  · exact (contDiff_norm_sq ℝ).div_const _
  · intro i
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

theorem not_stable (hr : StrictMono r) (K : ℕ) (hk : 1 ≤ K) :
    ¬ PenaltyParameterStabilizesAt (run r hp) K := by
  intro hs
  have ha := active r hp
  have hi : IsSourcePenaltyParameterIndex (run r hp) (K+1) 0 := by
    simp [IsSourcePenaltyParameterIndex,run]
  have he := hs.eventually_eq (K+1) (Nat.le_succ _) 0 hi
  rw [sourcePenaltyParameter_eq_sigma_of_no_terminatedAt _ (by omega) (ha.through _),
    sourcePenaltyParameter_eq_sigma_of_no_terminatedAt _ hk (ha.through _)] at he
  exact (hr (Nat.lt_succ_self K)).ne he.symm

/-- Even positive, bounded, strictly increasing choices pass Step 3. -/
theorem counterexample :
    ∃ p : SmoothExactPenaltyMethod 2 1,
      Regular problem p ∧ InfiniteRun p ∧
      (∀ k i, 0 < p.sigma k i ∧ p.sigma k i ≤ 2) ∧
      (∀ k, p.sigmaStart k ≤ p.acceptedPenaltyParameter k) ∧
      (∀ K, 1 ≤ K → ¬ PenaltyParameterStabilizesAt p K) := by
  let f (k : ℕ) := 2 - t k
  have ha (k : ℕ) : 0 < f k ∧ f k ≤ 2 := by
    unfold f
    constructor <;> linarith [(t_bounds k).1,(t_bounds k).2]
  have hm : StrictMono f := strictMono_nat_of_lt_succ fun k => by
    have ht : t (k+1) = t k / 2 := by unfold t; rw [pow_succ]; ring
    unfold f
    linarith [(t_bounds k).1]
  have h0 := (ha 0).1
  exact ⟨run f h0, regular f h0, active f h0, fun k _ => ha k,
    fun k => hm.monotone (Nat.sub_le k 1), not_stable f h0 hm⟩


/-- A concrete execution outside the fixed-from-the-start model. The
penalty changes at the first two stages, then remains equal to three. -/
theorem adaptive_example :
    ∃ p : SmoothExactPenaltyMethod 2 1,
      Regular problem p ∧ InfiniteRun p ∧ p.PenaltyPolicy 1 3 ∧
      p.sigmaStart 1 < p.sigma 1 0 ∧ p.sigmaStart 2 < p.sigma 2 0 ∧
      (∃ K, 1 ≤ K ∧ AllTrialsStable p K) ∧
        Filter.Tendsto (fun k => ‖p.sourceSearchDirection k‖) Filter.atTop (nhds 0) := by
  let f (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 2 else 3
  have h0 : 0 < f 0 := by norm_num [f]
  have hv : (run f h0).PenaltyPolicy 1 3 := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · intro k _ i _
      change 0 < f k
      unfold f
      split_ifs <;> norm_num
    intro k hk
    have h₁ := hk.1
    change (∀ i, i ≤ 0 → f k = f (k-1)) ∨ f (k-1) < 3 ∧ f (k-1) + 1 ≤ f k
    rcases lt_or_ge k 3 with h|h
    · interval_cases k <;> norm_num [f]
    left
    intro i _
    simp [f, show k ≠ 0 by omega, show k ≠ 1 by omega,
      show k-1 ≠ 0 by omega,show k-1 ≠ 1 by omega]
  refine ⟨_, regular f h0, active f h0, hv, ?_, ?_,
    penalty_and_direction (regular f h0) hv (c2.1.of_le (by norm_num))
      (fun i => (c2.2 i).of_le (by norm_num))⟩
  · change f 0 < f 1
    norm_num [f]
  · change f 1 < f 2
    norm_num [f]

end AdaptivePowellYuan.Example
