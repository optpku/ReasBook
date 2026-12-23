/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4.Counterexample.Solution
import Mathlib.Tactic.LinearCombination

/-! # The Newton direction and its uniqueness at every live iteration -/

noncomputable section

namespace LagrangeNewtonExample

open scoped Gradient

abbrev W (x : X) (lam : V) :=
  hessianMatrixAt (fun y => problem.lagrangian y lam) x

theorem merit_eq (x : X) :
    lagrangeNewtonMeritFunction problem x multiplier = merit (x 0) (x 1) := by
  rw [lagrangeNewtonMeritFunction_eq, WithLp.prod_norm_sq_eq_of_L2]
  change ‖gradient problem.objective x -
      Matrix.toEuclideanLin (problem.constraintGradientMatrix x) multiplier‖^2 +
    ‖problem.constraintVector x‖^2 = _
  rw [grad_obj, matrix_apply, multiplier₀, one_smul, add_sub_cancel_right,
    grad_cost, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, merit, Real.norm_eq_abs, EqualityConstrainedProblem.constraintVector,
    problem, con]

theorem solves (k : ℕ) {u : ℝ} (hu : 0 < u) :
    lagrangeNewtonDirectionEquation problem W k (point u) multiplier (step u) 0 = 0 := by
  have hr : r (-(4*u^2)) u = 0 := by unfold r; ring
  apply Prod.ext
  · change Matrix.toEuclideanLin (W (point u) multiplier) (step u) -
      Matrix.toEuclideanLin (problem.constraintGradientMatrix (point u)) 0 +
      (gradient problem.objective (point u) -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix (point u)) multiplier) = 0
    rw [map_zero, sub_zero, grad_obj, matrix_apply, multiplier₀,
      one_smul, add_sub_cancel_right, grad_cost, W, lag_eq, hess_matrix, hess_cost]
    ext i
    fin_cases i <;>
      simp [normal, lateral, hr, hn, ht, b, d] <;> field_simp <;> ring
  · ext i
    change con (point u) + (step u).ofLp ⬝ᵥ (gradient con (point u)).ofLp = 0
    rw [grad_con]
    simp [dotProduct, Fin.sum_univ_two, con, c, tangentC, hr]
    field_simp
    ring

/-- A two by two elimination in the moving coordinates `(r,y)`.
The reduced Hessian is positive for the entire orbit, although its limit at
the wrong multiplier is singular. -/
theorem eliminate {u z w l : ℝ} (hu : 0 < u) (hs : u^2 ≤ 1/64)
    (h₀ : d u*z + (4*u^3-4/3*u)*w = (1-u^2)*l)
    (h₁ : (4*u^3-4/3*u)*z + (8+24*u^2+8*b u)*w = -2*u*l)
    (h₂ : (1-u^2)*z - 2*u*w = 0) :
    z = 0 ∧ w = 0 ∧ l = 0 := by
  have hr : 0 < 1-u^2 := by linarith
  have hpos : 0 < u^2 * (12 - 56/3*u^2 - 28/3*u^4 + 8*u^6) := by
    apply mul_pos (by positivity)
    have hh := pow_le_pow_left₀ (sq_nonneg u) hs 2
    linarith only [hs, hh, show 0 ≤ u^6 by positivity]
  have hw : (u^2 * (12 - 56/3*u^2 - 28/3*u^4 + 8*u^6))*w = 0 := by
    unfold d at h₀
    unfold b at h₁
    linear_combination
      (2*u*(1-u^2))*h₀ + (1-u^2)^2*h₁ -
      (2*u*(-1/3-8/3*u^2+u^4) + (1-u^2)*(4*u^3-4/3*u))*h₂
  have hw' := (mul_eq_zero.mp hw).resolve_left hpos.ne'
  rw [hw', mul_zero, sub_zero] at h₂
  have hz := (mul_eq_zero.mp h₂).resolve_left hr.ne'
  rw [hz, hw', mul_zero, mul_zero, add_zero] at h₀
  exact ⟨hz, hw', (mul_eq_zero.mp h₀.symm).resolve_left hr.ne'⟩

theorem homogeneous {u : ℝ} (hu : 0 < u) (hs : u^2 ≤ 1/64) (p : X) (v : V)
    (ha : Matrix.toEuclideanLin (W (point u) multiplier) p =
      Matrix.toEuclideanLin (problem.constraintGradientMatrix (point u)) v)
    (hb : p.ofLp ⬝ᵥ (gradient con (point u)).ofLp = 0) :
    p = 0 ∧ v = 0 := by
  have hr : r (-(4*u^2)) u = 0 := by unfold r; ring
  rw [W, lag_eq, hess_matrix, hess_cost, matrix_apply, grad_con] at ha
  have h₀ := congrArg (fun x : X => x 0) ha
  have h₁ := congrArg (fun x : X => x 1) ha
  rw [grad_con] at hb
  simp [dotProduct, Fin.sum_univ_two, tangentC, hr, ht, hn] at h₀ h₁ hb
  obtain ⟨hz, hw, hv⟩ := eliminate (z := p 0+8*u*p 1) (w := p 1) (l := v 0) hu hs
    (by linarith only [h₀]) (by linarith only [h₁, congrArg (8*u*·) h₀])
    (by linarith only [hb])
  constructor
  · ext i
    fin_cases i
    · simpa [hw] using hz
    · exact hw
  · ext i
    fin_cases i
    exact hv

/-- No choice between different solutions of the Newton system is involved. -/
theorem unique (k : ℕ) {u : ℝ} (hu : 0 < u) (hs : u^2 ≤ 1/64)
    (p : X) (v : V)
    (he : lagrangeNewtonDirectionEquation problem W k (point u) multiplier p v = 0) :
    p = step u ∧ v = 0 := by
  have h := he.trans (solves k hu).symm
  have ha := congrArg Prod.fst h
  have hb := congrArg (fun z : X × V => z.2 0) h
  dsimp only [lagrangeNewtonDirectionEquation] at ha hb
  have hf := add_right_cancel ha
  rw [map_zero, sub_zero] at hf
  have hg : Matrix.toEuclideanLin (W (point u) multiplier) (p - step u) =
      Matrix.toEuclideanLin (problem.constraintGradientMatrix (point u)) v := by
    rw [map_sub]
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp hf).trans (add_comm _ _))
  change con (point u) + p.ofLp ⬝ᵥ (gradient con (point u)).ofLp =
      con (point u) + (step u).ofLp ⬝ᵥ (gradient con (point u)).ofLp at hb
  have hh : (p - step u).ofLp ⬝ᵥ (gradient con (point u)).ofLp = 0 := by
    change (p.ofLp - (step u).ofLp) ⬝ᵥ _ = 0
    rw [sub_dotProduct, sub_eq_zero]
    exact add_left_cancel hb
  obtain ⟨h₁, h₂⟩ := homogeneous hu hs _ _ hg hh
  exact ⟨sub_eq_zero.mp h₁, h₂⟩

end LagrangeNewtonExample
