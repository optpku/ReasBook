/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Secant
import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7
import ReasLib.Optimization.LineSearch.UniformCurvature
import ReasLib.Analysis.Calculus.Gradient.LineDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # A uniformly positive Hessian with one nonlinear direction -/

noncomputable section

namespace TwoStepRestart

abbrev V := EuclideanSpace ℝ (Fin 2)

def sumCoord (x : V) : ℝ := x 0 + x 1

def f (x : V) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 / 2 + (sumCoord x - Real.arctan (sumCoord x))/100

def G (x : V) : V := !₂[2*x 0 + bump (sumCoord x), x 1 + bump (sumCoord x)]

@[simp] theorem G₀ (x : V) : G x 0 = 2*x 0 + bump (sumCoord x) := rfl
@[simp] theorem G₁ (x : V) : G x 1 = x 1 + bump (sumCoord x) := rfl

theorem dot (x y : V) : inner ℝ x y = x 0*y 0 + x 1*y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_sq (x : V) : ‖x‖^2 = x 0^2+x 1^2 := by
  rw [← real_inner_self_eq_norm_sq, dot, sq, sq]

theorem smooth : ContDiff ℝ 3 f := by
  have hq : ContDiff ℝ 3 (fun x : V => x 0^2 + x 1^2/2) := by fun_prop
  have hs : ContDiff ℝ 3 sumCoord := by unfold sumCoord; fun_prop
  exact hq.add ((hs.sub (Real.contDiff_arctan.comp hs)).div_const 100)

theorem coord_d (x v : V) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => (x+t • v) i) (v i) 0 := by
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (x i)

theorem sum_d (x v : V) :
    HasDerivAt (fun t : ℝ => sumCoord (x+t • v)) (sumCoord v) 0 :=
  (coord_d x v 0).fun_add (coord_d x v 1)

theorem grad (x : V) : gradient f x = G x := by
  apply ext_inner_right ℝ
  intro v
  apply ((smooth.differentiable (by norm_num) x).hasDerivAt_line_inner_gradient f x v).unique
  have ha := sum_d x v
  have hb := (Real.hasDerivAt_arctan _).comp 0 ha
  have hc := ((coord_d x v 0).fun_pow 2).fun_add (((coord_d x v 1).fun_pow 2).div_const 2)
  refine (hc.fun_add ((ha.fun_sub hb).div_const 100)).congr_deriv ?_
  rw [dot, G₀, G₁]
  norm_num [bump, sumCoord]
  field_simp
  ring

theorem dbump (z : ℝ) : HasDerivAt bump (slope z z) z := by
  have h := (hasDerivAt_id' z).fun_pow 2
  have hp : 100*(1+z^2) ≠ 0 := by positivity
  refine (h.div ((h.const_add 1).const_mul 100) hp).congr_deriv ?_
  norm_num [slope]
  field_simp
  ring

theorem quad (x v : V) :
    inner ℝ (fderiv ℝ (gradient f) x v) v =
      2*(v 0)^2 + (v 1)^2 + slope (sumCoord x) (sumCoord x)*(sumCoord v)^2 := by
  have hg : ContDiffAt ℝ 2 (gradient f) x := by
    change ContDiffAt ℝ 2 (((InnerProductSpace.toDual ℝ V).symm) ∘ fderiv ℝ f) x
    exact (InnerProductSpace.toDual ℝ V).symm.contDiff.contDiffAt.comp
      x smooth.contDiffAt.fderiv_right_succ
  have hl : HasDerivAt (fun t : ℝ => gradient f (x+t • v))
      (fderiv ℝ (gradient f) x v) 0 :=
    (hg.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt v
  have hd := hl.inner ℝ (hasDerivAt_const 0 v)
  simp only [inner_zero_right, zero_add] at hd
  apply hd.unique
  simp only [grad, dot, G₀, G₁]
  have hb := (dbump _).comp 0 (sum_d x v)
  have h₀ := (((coord_d x v 0).const_mul 2).fun_add hb).mul_const (v 0)
  have h₁ := ((coord_d x v 1).fun_add hb).mul_const (v 1)
  refine (h₀.fun_add h₁).congr_deriv ?_
  simp only [zero_smul, add_zero, sumCoord]
  ring

theorem curv (x v : V) :
    1/2 * ‖v‖^2 ≤ inner ℝ (fderiv ℝ (gradient f) x v) v ∧
    inner ℝ (fderiv ℝ (gradient f) x v) v ≤ 3*‖v‖^2 := by
  rw [quad, norm_sq]
  obtain ⟨hl,hu⟩ := abs_le.mp (slope_le (sumCoord x) (sumCoord x))
  have hs : sumCoord v ^ 2 ≤ 2*((v 0)^2+(v 1)^2) := by
    unfold sumCoord
    nlinarith [sq_nonneg (v 0 - v 1)]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (sumCoord v)),
    mul_le_mul_of_nonneg_right hu (sq_nonneg (sumCoord v)), hs, sq_nonneg (v 0), sq_nonneg (v 1)]

theorem core (x : V) (u : ℕ → V) : HasRestartRateCoreAssumptions f x u := by
  refine ⟨smooth, ⟨1/2, by norm_num, ?_⟩, ⟨3, by norm_num, ?_⟩⟩
  all_goals
    intro z _ v
    have h : ContDiffAt ℝ 2 f z := (smooth.of_le (by norm_num)).contDiffAt
    rw [← hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt h,
      hessianQuadraticAt, real_inner_comm]
    first | exact (curv z v).1 | exact (curv z v).2

theorem station : IsStationaryPoint f 0 := by
  rw [isStationaryPoint_iff, grad]
  refine ⟨?_, smooth.differentiable (by norm_num) 0⟩
  ext i
  fin_cases i <;> simp [G, bump, sumCoord]

theorem search {x e : V} (hd : inner ℝ (G x) e < 0) :
    ∃ a : ℝ, 0 < a ∧ IsExactLineSearchStepOnNonnegativeRay f x e a ∧
      inner ℝ (G (x + a • e)) e = 0 ∧
      ∀ b, IsExactLineSearchStepOnNonnegativeRay f x e b → b = a := by
  rw [← grad] at hd
  obtain ⟨a, ha, _, hh, he, hu⟩ :=
    LineSearch.exists_unique_exact_of_hessian (by norm_num : (0:ℝ) < 1/2)
      (smooth.of_le (by norm_num)) (fun z v => (curv z v).1) hd
  rw [grad] at he
  exact ⟨a,ha,hh,he,hu⟩

end TwoStepRestart
