/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Example
import ReasLib.Analysis.Calculus.TruncatedCubic

/-!
# Backtracking across the edge of a flat part of the feasible curve

For the equality `v + max (-u) 0 ^ 3 = 0`, all points `(u, 0)` with `u ≥ 0`
are feasible. A negative first coordinate incurs a sixth-power penalty.
The quadratic subproblem and the slope test at a positive iterate see
only the flat part. This file computes the full nonlinear trial path,
including the Fletcher multiplier estimate on the curved side.
-/

noncomputable section

namespace AdaptivePowellYuan.Curve

open Example Set
open scoped Gradient

structure Cost where
  F : ℝ → ℝ
  G : ℝ → ℝ
  deriv : ∀ u, HasDerivAt F (G u) u
  smooth : ContDiff ℝ 2 F

variable (f : Cost)

def P (u : ℝ) := max (-u) 0 ^ 3
def D (u : ℝ) := -(3 * max (-u) 0 ^ 2)
def normal (u : ℝ) : X := !₂[D u,1]

theorem flat {u : ℝ} (hu : 0 ≤ u) : P u = 0 ∧ D u = 0 := by
  simp [P,D,max_eq_right (neg_nonpos.mpr hu)]

def q : EqualityConstrainedProblem 2 1 where
  objective x := f.F (x 0)
  constraint _ x := x 1 + P (x 0)

def A (u : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => normal u i
def plus (x : X) : Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ i => normal (x 0) i / (1 + D (x 0) ^ 2)
def jac (x : X) : V →L[ℝ] X :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (normal (x 0))

theorem c2 : ContDiff ℝ 2 (q f).objective ∧ ∀ i, ContDiff ℝ 2 ((q f).constraint i) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := 2)
  refine ⟨f.smooth.comp h, fun _ => ?_⟩
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add
    (Real.contDiff_max_zero_cube.comp h.neg)

theorem grad_obj (x : X) :
    HasGradientAt (q f).objective (axis (f.G (x 0))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (f.deriv _).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  convert! h using 1
  ext y
  simp [dot]

theorem grad_con (i : Fin 1) (x : X) :
    HasGradientAt ((q f).constraint i) (normal (x 0)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.add
    ((Real.hasDerivAt_max_zero_cube _).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.neg)
  convert! h using 1
  ext y
  simp [dot,normal,D]
  ring

theorem matrix_eq (x : X) : (q f).constraintGradientMatrix x = A (x 0) := by
  ext i j
  exact congrArg (fun y : X => y i) (grad_con f j x).gradient

theorem full_rank (x : X) :
    Function.Injective (Matrix.toEuclideanLin ((q f).constraintGradientMatrix x)) := by
  rw [matrix_eq]
  intro a b h
  have hv := congrArg (fun u : X => u 1) h
  ext i
  fin_cases i
  change ((Matrix.toLpLin 2 2) (A (x 0)) a).ofLp 1 =
    ((Matrix.toLpLin 2 2) (A (x 0)) b).ofLp 1 at hv
  simpa [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,A,normal] using hv

theorem inverse : isConstraintJacobianPseudoInverseField (q f).constraintVector plus := by
  intro x
  have he : constraintJacobian (q f).constraintVector x = A (x 0) := matrix_eq f x
  unfold isChosenPseudoInverseAt
  rw [he]
  have h : 0 < 1 + D (x 0) ^ 2 := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [plus,A,normal,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

theorem combine_eq (x : X) (y : V) : jac x y = (q f).constraintGradientCombination x y := by
  simp only [EqualityConstrainedProblem.constraintGradientCombination,Fin.sum_univ_one]
  change (y 0) • normal (x 0) = (y 0) • ∇ ((q f).constraint 0) x
  rw [(grad_con f _ x).gradient]

theorem jac_axis {u : ℝ} (hu : 0 ≤ u) : jac (axis u) = J := by
  simp only [jac,axis₀,normal,(flat hu).2]
  rfl

theorem residual_eq (u : ℝ) (i : Fin 1) : (q f).constraintVector (axis u) i = P u := by
  change (axis u) 1 + P (axis u 0) = _
  simp

theorem feasible_axis {u : ℝ} (hu : 0 ≤ u) : (q f).constraintVector (axis u) = 0 := by
  ext i
  exact (residual_eq f u i).trans (flat hu).1

def multiplier (u : ℝ) : ℝ := D u * f.G u / (1 + D u ^ 2)

theorem estimate (u : ℝ) :
    fletcherMultiplierEstimate1023 (q f).objective plus (axis u) 0 = multiplier f u := by
  unfold fletcherMultiplierEstimate1023
  rw [(grad_obj f _).gradient,axis₀]
  change (Matrix.toLpLin 2 2 (plus (axis u)) (axis (f.G u))).ofLp 0 = _
  simp [Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,plus,normal,multiplier]
  ring

theorem move (x d a : ℝ) :
    axis x + a • axis (-d) = axis (x - a*d) := by
  ext i
  fin_cases i <;> simp
  ring

def merit (x d b s z : ℝ) : ℝ :=
  f.F (x - z*d) - z/b * multiplier f (x - b*d) * P (x - z*d) + s/2 * P (x - z*d)^2

theorem path_eq {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (d s a : ℝ) :
    smoothExactPenaltyTrialPath (q f) plus (axis x) (axis (-d)) b s a = merit f x d b s (a*b) := by
  have hx' : multiplier f x = 0 := by simp [multiplier,(flat hx).2]
  unfold smoothExactPenaltyTrialPath
  simp only [move,dotProduct,Fin.sum_univ_one,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,
    smul_eq_mul,estimate,hx',EuclideanSpace.real_norm_sq_eq,residual_eq]
  change f.F (x - a*b*d) - (0 + a * (multiplier f (x - b*d) - 0)) * P (x - a*b*d) +
    1/2 * s * P (x - a*b*d)^2 = _
  rw [merit,mul_div_cancel_right₀ _ hb.ne']
  ring

theorem merit_flat {x d b s z : ℝ} (h : 0 ≤ x - z*d) :
    merit f x d b s z = f.F (x - z*d) := by simp [merit,(flat h).1]

theorem merit_zero {x : ℝ} (hx : 0 ≤ x) (d b s : ℝ) : merit f x d b s 0 = f.F x := by
  simp [merit,(flat hx).1]

theorem merit_deriv {x : ℝ} (hx : 0 < x) (d b s : ℝ) :
    HasDerivAt (merit f x d b s) (-(f.G x * d)) 0 := by
  have h : HasDerivAt (fun z => f.F (x - z*d)) (-(f.G x * d)) 0 := by
    have hg := (f.deriv _).comp (0 : ℝ) (((hasDerivAt_id' (0 : ℝ)).mul_const d).const_sub x)
    simpa [Function.comp_def] using hg
  apply h.congr_of_eventuallyEq
  have hc : Continuous (fun z : ℝ => x - z*d) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 0 < x - 0*d by simpa using hx))]
    with z hz
  exact merit_flat f (le_of_lt hz)

end AdaptivePowellYuan.Curve
