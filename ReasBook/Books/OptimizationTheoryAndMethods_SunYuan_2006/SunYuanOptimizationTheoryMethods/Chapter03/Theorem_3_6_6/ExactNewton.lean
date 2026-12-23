/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The exact Newton iteration can have order 3/2 at a regular zero

The Taylor remainder in (3.6.30) is not quadratic under (A1)–(A3).
On the positive half-line, take f(t) = t + t √t. Its derivative is continuous
at zero but not Lipschitz there. We use a single Euclidean coordinate so the
conclusion has exactly the ambient space of Sun and Yuan's Theorem 3.6.6.
-/

open Topology Filter Asymptotics
noncomputable section

namespace SunYuan.NewtonThreeHalves

local notation "X" => EuclideanSpace ℝ (Fin 1)

private def g (t : ℝ) : ℝ := t * Real.sqrt t

private theorem deriv_g (t : ℝ) :
    HasDerivAt g (3 / 2 * Real.sqrt t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_sqrt ht.ne)
    simpa [Real.sqrt_eq_zero_of_nonpos ht.le] using! h
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [g, zero_add, sub_zero, smul_eq_mul, Real.sqrt_zero, mul_zero]
    have h : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 0 := hx
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · have h := (hasDerivAt_id' t).mul (Real.hasDerivAt_sqrt ht.ne')
    have heq : 1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t)) = 3 / 2 * Real.sqrt t := by
      have hs := Real.sqrt_pos.mpr ht
      field_simp
      nlinarith [Real.sq_sqrt ht.le]
    rw [← heq]
    exact h

/-- Derivative of the scalar part of the example, including the join at zero. -/
theorem deriv_three_halves (t : ℝ) :
    HasDerivAt (fun x : ℝ => x * Real.sqrt x) (3 / 2 * Real.sqrt t) t := deriv_g t

private theorem g_contDiff : ContDiff ℝ 1 g := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (deriv_g t).differentiableAt, ?_⟩
  rw [show deriv g = fun t => 3 / 2 * Real.sqrt t from funext fun t => (deriv_g t).deriv]
  exact continuous_const.mul Real.continuous_sqrt

private def e : X := EuclideanSpace.single 0 1

@[simp] private theorem e_zero : e 0 = 1 := by simp [e]
@[simp] private theorem e_norm : ‖e‖ = 1 := by simp [e]

private def F (x : X) : X := x + g (x 0) • e

private theorem f_contDiff : ContDiff ℝ 1 F := by
  have hp : ContDiff ℝ 1 (fun x : X => x 0) := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).contDiff
  exact contDiff_id.add ((g_contDiff.comp hp).smul contDiff_const)

private theorem regular : IsRegularZero F 0 := by
  refine ⟨by simp [F, g], ⟨Set.univ, univ_mem, f_contDiff.contDiffOn⟩, ?_⟩
  let p : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hz : 3 / 2 * Real.sqrt (p 0) = 0 := by simp
  have hg := (deriv_g (p 0)).comp_hasFDerivAt 0 (p.hasFDerivAt (x := 0))
  rw [hz] at hg
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).add (hg.smul_const e)
  have hd : fderiv ℝ F (0 : X) = ContinuousLinearMap.id ℝ X := by
    refine h.fderiv.trans ?_
    ext x
    simp
  rw [hd]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.id ℝ X) rfl rfl

private theorem image_axis (t : ℝ) : F (t • e) = (t + g t) • e := by
  simp [F, add_smul]

private theorem deriv_axis (t : ℝ) :
    fderiv ℝ F (t • e) e = (1 + 3 / 2 * Real.sqrt t) • e := by
  have he : HasDerivAt (fun t : ℝ => t • e) e t := by
    simpa using (hasDerivAt_id' t).smul_const e
  have hf := (f_contDiff.differentiable (by simp) (t • e)).hasFDerivAt
  have h := hf.comp_hasDerivAt t he
  rw [show F ∘ (fun t : ℝ => t • e) = (fun t => (t + g t) • e) from funext image_axis] at h
  exact h.unique (((hasDerivAt_id' t).add (deriv_g t)).smul_const e)

private def t (a : ℝ) : ℕ → ℝ
  | 0 => a
  | k + 1 => t a k * Real.sqrt (t a k) / (2 + 3 * Real.sqrt (t a k))

private theorem pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < t a k := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [t]; positivity

private def orbit (a : ℝ) (k : ℕ) : X := t a k • e

private theorem norm_eq {a : ℝ} (ha : 0 < a) (k : ℕ) : ‖orbit a k‖ = t a k := by
  simp [orbit, norm_smul, abs_of_pos (pos ha k)]

private theorem exact_step (a : ℝ) :
    IsInexactNewtonSequence F (orbit a) (fun k => orbit a (k + 1) - orbit a k)
      (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun k => (f_contDiff.differentiable (by simp) _).hasFDerivAt, ?_,
    fun k => by simp, fun k => by simp⟩
  intro k
  simp only [orbit, ← sub_smul, map_smul, deriv_axis, smul_smul, image_axis, add_zero,
    ← neg_smul]
  congr 1
  rw [t]
  unfold g
  have hd : 0 < 2 + 3 * Real.sqrt (t a k) := by positivity
  field_simp
  ring

private theorem scalar_limit {a : ℝ} (ha : 0 < a) : Tendsto (t a) atTop (𝓝 0) := by
  have hub (k : ℕ) : t a k ≤ ((1 : ℝ) / 2) ^ k * a := by
    induction k with
    | zero => simp [t]
    | succ k ih =>
      have h : t a (k + 1) ≤ 1 / 2 * t a k := by
        rw [t, div_le_iff₀ (by positivity)]
        nlinarith [pos ha k, mul_nonneg (pos ha k).le (Real.sqrt_nonneg (t a k))]
      rw [pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  refine squeeze_zero (fun k => (pos ha k).le) hub ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const a

private theorem fails_quadratic {a : ℝ} (ha : 0 < a) :
    ¬ HasQuadraticConvergenceTo (orbit a) 0 := by
  intro h
  obtain ⟨C, hb⟩ := h.isBigO.bound
  have hlim : Tendsto (fun k => C * Real.sqrt (t a k) * (2 + 3 * Real.sqrt (t a k)))
      atTop (𝓝 0) := by
    have hs := (scalar_limit ha).sqrt
    simpa using (hs.const_mul C).mul (tendsto_const_nhds (x := (2:ℝ)) |>.add (hs.const_mul 3))
  have hle : (1 : ℝ) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [hb] with k hk
    have hp := pos ha k
    have hs := Real.sqrt_pos.mpr hp
    have hn : t a (k+1) ≤ C * t a k ^ 2 := by
      simpa [norm_eq ha, abs_of_pos (pos ha (k+1)), abs_of_pos hp] using hk
    rw [t, div_le_iff₀ (by positivity)] at hn
    apply le_of_mul_le_mul_left _ (mul_pos hp hs)
    calc
      t a k * Real.sqrt (t a k) * 1 = t a k * Real.sqrt (t a k) := mul_one _
      _ ≤ _ := hn
      _ = t a k * Real.sqrt (t a k) *
          (C * Real.sqrt (t a k) * (2 + 3 * Real.sqrt (t a k))) := by
        have he := Real.sq_sqrt hp.le
        linear_combination -C * t a k * (2 + 3 * Real.sqrt (t a k)) * he
  exact not_le.mpr zero_lt_one hle

/-- Even exact Newton, with zero residual and zero forcing, can fail to
converge quadratically under (A1)–(A3). Every radius admits such a start. -/
theorem exists_regularZero_not_quadratic_with_formula :
    ∃ f : X → X, (∀ x, f x = x + (x 0 * Real.sqrt (x 0)) • EuclideanSpace.single 0 1) ∧
      IsRegularZero f 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ x s : ℕ → X,
        ‖x 0‖ < ε ∧ IsInexactNewtonSequence f x s (fun _ => 0) (fun _ => 0) ∧
        HasInexactNewtonForcingBound (fun _ => 0) 0 ∧
        (fun _ : ℕ => (0 : ℝ)) =O[atTop] (fun k => ‖f (x k)‖) ∧
        Tendsto x atTop (𝓝 0) ∧ ¬ HasQuadraticConvergenceTo x 0 := by
  refine ⟨F, fun _ => rfl, regular, ?_⟩
  intro ε hε
  have ha := half_pos hε
  refine ⟨orbit (ε/2), _, ?_, exact_step _, ⟨fun _ => le_rfl, fun _ => le_rfl⟩,
    isBigO_zero _ _, ?_, fails_quadratic ha⟩
  · rw [norm_eq ha, t]
    exact half_lt_self hε
  · simpa using! (scalar_limit ha).smul_const e

/-- Existence form, omitting the formula for the witness. -/
theorem exists_regularZero_not_quadratic :
    ∃ f : X → X, IsRegularZero f 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ x s : ℕ → X,
        ‖x 0‖ < ε ∧ IsInexactNewtonSequence f x s (fun _ => 0) (fun _ => 0) ∧
        HasInexactNewtonForcingBound (fun _ => 0) 0 ∧
        (fun _ : ℕ => (0 : ℝ)) =O[atTop] (fun k => ‖f (x k)‖) ∧
        Tendsto x atTop (𝓝 0) ∧ ¬ HasQuadraticConvergenceTo x 0 := by
  obtain ⟨F, _, h⟩ := exists_regularZero_not_quadratic_with_formula
  exact ⟨F, h⟩

end SunYuan.NewtonThreeHalves
