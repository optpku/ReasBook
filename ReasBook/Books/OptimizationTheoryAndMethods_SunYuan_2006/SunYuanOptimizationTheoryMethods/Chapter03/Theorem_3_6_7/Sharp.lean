/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6.ExactNewton

/-!
# Sharpness of Sun–Yuan 3.6.7

The two obstructions for regular zeros in 3.6.6 persist in minimization problems.
The examples below have a strict minimizer and positive definite Hessian at zero.
-/

open Filter Asymptotics Topology
open SunYuan.NewtonThreeHalves
noncomputable section

namespace SunYuan.NewtonMinimization

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "X" => EuclideanSpace ℝ (Fin 1)

def quadratic (x : V) : ℝ := x 0 * x 0 + 1 / 4 * (x 1 * x 1)

private lemma quadratic_gradient (x : V) :
    gradient quadratic x = WithLp.toLp 2 ![(2 : ℝ) * x 0, ((2 : ℝ)⁻¹) * x 1] := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp := p.hasFDerivAt (x := x)
  have hq := q.hasFDerivAt (x := x)
  have hg := (hp.mul hp).add ((hq.mul hq).const_mul (1 / 4))
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hg using 1
  ext v
  simp [p, q, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma quadratic_pos (v : V) (hv : v ≠ 0) :
    0 < hessianQuadraticAt quadratic 0 v := by
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  let q : V →L[ℝ] ℝ := EuclideanSpace.proj 1
  let L := p.smulRight (EuclideanSpace.single 0 (2 : ℝ) : V) +
    q.smulRight (EuclideanSpace.single 1 ((2 : ℝ)⁻¹) : V)
  have hl : gradient quadratic = ⇑L := by
    funext x
    rw [quadratic_gradient]
    ext i
    fin_cases i <;> simp [L, p, q, mul_comm]
  have hv' : 0 < inner ℝ v v := real_inner_self_pos.mpr hv
  change 0 < inner ℝ v (fderiv ℝ (gradient quadratic) 0 v)
  rw [hl, L.hasFDerivAt.fderiv, show L v = _ from (congrFun hl v).symm, quadratic_gradient]
  rw [PiLp.inner_apply] at hv'
  simp [PiLp.inner_apply, Fin.sum_univ_two] at hv' ⊢
  nlinarith [sq_nonneg (v 0)]

def power (x : X) : ℝ := x 0 * x 0 * (1 / 2 + 2 / 5 * Real.sqrt (x 0))

private lemma power_gradient (x : X) :
    gradient power x = x + (x 0 * Real.sqrt (x 0)) • EuclideanSpace.single 0 1 := by
  let p : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp := p.hasFDerivAt (x := x)
  have hg := (deriv_three_halves (p x)).comp_hasFDerivAt x hp
  have hd := ((hp.mul hp).const_mul (1/2)).add ((hp.mul hg).const_mul (2/5))
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! hd using 1
  · funext y
    simp [power, p]
    ring
  · ext v
    simp [p, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    ring

private lemma power_pos (v : X) (hv : v ≠ 0) : 0 < hessianQuadraticAt power 0 v := by
  let p : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hg := (deriv_three_halves (p 0)).comp_hasFDerivAt 0 (p.hasFDerivAt (x := 0))
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).add
    (hg.smul_const (EuclideanSpace.single 0 1 : X))
  have he : gradient power =
      fun y : X => y + (p y * Real.sqrt (p y)) • EuclideanSpace.single 0 1 :=
    funext power_gradient
  have ht : fderiv ℝ (gradient power) 0 = ContinuousLinearMap.id ℝ X := by
    rw [he]
    refine h.fderiv.trans ?_
    ext y
    simp
  change 0 < inner ℝ v (fderiv ℝ (gradient power) 0 v)
  rw [ht]
  exact real_inner_self_pos.mpr hv

/-- The linear assertion (3.6.43) fails for a diagonal positive definite
quadratic in two variables, even with constant forcing 3/4. -/
theorem not_eventually_linear :
    ∃ (f : V → ℝ) (U : Set V), IsLocalMin f 0 ∧ (0 : V) ∈ U ∧ IsOpen U ∧
    ContDiffOn ℝ 1 (gradient f) U ∧ (∀ v : V, v ≠ 0 → 0 < hessianQuadraticAt f 0 v) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x s r : ℕ → V, ∃ η : ℕ → ℝ,
      ‖x 0 - 0‖ < ε ∧ IsInexactNewtonSequence (gradient f) x s r η ∧
      HasInexactNewtonForcingBound η (3 / 4) ∧
      Tendsto x atTop (𝓝 0) ∧ ¬ HasEventuallyLinearConvergenceTo x 0 := by
  obtain ⟨F, hF, hreg, hr⟩ := exists_regularZero_not_eventuallyLinear_inexactNewton_with_formula
  have hg : gradient quadratic = F := funext fun x => (quadratic_gradient x).trans (hF x).symm
  obtain ⟨U, hU, hC⟩ := hreg.2.1
  refine ⟨quadratic, interior U, ?_, mem_interior_iff_mem_nhds.mpr hU, isOpen_interior,
    by rw [hg]; exact hC.mono interior_subset, quadratic_pos, ?_⟩
  · apply Eventually.of_forall
    intro y
    change quadratic 0 ≤ quadratic y
    simp only [quadratic, PiLp.zero_apply, mul_zero, add_zero]
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg (by norm_num) (mul_self_nonneg _))
  · simpa only [hg, sub_zero] using hr

/-- With merely continuous Hessian the quadratic conclusion can fail with
zero residual and zero forcing, even in dimension one. -/
theorem not_quadratic :
    ∃ (f : X → ℝ) (U : Set X), IsLocalMin f 0 ∧ (0 : X) ∈ U ∧ IsOpen U ∧
    ContDiffOn ℝ 1 (gradient f) U ∧ (∀ v : X, v ≠ 0 → 0 < hessianQuadraticAt f 0 v) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x s r : ℕ → X, ∃ η : ℕ → ℝ,
      ‖x 0 - 0‖ < ε ∧ IsInexactNewtonSequence (gradient f) x s r η ∧
      HasInexactNewtonForcingBound η 0 ∧
      ((fun k => ‖r k‖) =O[atTop] fun k => ‖gradient f (x k)‖^2) ∧
      Tendsto x atTop (𝓝 0) ∧ ¬ HasQuadraticConvergenceTo x 0 := by
  obtain ⟨F, hF, hreg, hr⟩ := exists_regularZero_not_quadratic_with_formula
  have hg : gradient power = F := funext fun x => (power_gradient x).trans (hF x).symm
  obtain ⟨U, hU, hC⟩ := hreg.2.1
  refine ⟨power, interior U, ?_, mem_interior_iff_mem_nhds.mpr hU, isOpen_interior,
    by rw [hg]; exact hC.mono interior_subset, power_pos, ?_⟩
  · apply Eventually.of_forall
    intro y
    change power 0 ≤ power y
    simp only [power, PiLp.zero_apply, zero_mul]
    exact mul_nonneg (mul_self_nonneg _) (by positivity)
  · intro ε he
    obtain ⟨x, s, hx, hi, hη, _, ht, hq⟩ := hr ε he
    rw [hg]
    exact ⟨x, s, fun _ => 0, fun _ => 0, by rwa [sub_zero], hi, hη,
      by simp only [norm_zero]; exact isBigO_zero _ _, ht, hq⟩

end SunYuan.NewtonMinimization
