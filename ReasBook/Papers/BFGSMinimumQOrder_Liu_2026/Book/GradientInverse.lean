/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import Book.Sextic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open Filter Topology
open scoped ContDiff
noncomputable section
namespace BFGS.Sextic

theorem analytic : ContDiff ℝ ω sextic := by
  have e (i : Fin 2) : ContDiff ℝ ω (fun w : Space 2 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  unfold sextic
  dsimp only
  fun_prop

theorem gradient_analytic : ContDiff ℝ ω (gradient sextic) :=
  (InnerProductSpace.toDual ℝ (Space 2)).symm.toContinuousLinearEquiv.contDiff.comp
    (analytic.fderiv_right (by simp : ω + 1 ≤ (ω : WithTop ℕ∞)))

theorem gradient_origin :
    HasFDerivAt (gradient sextic)
      ((ContinuousLinearEquiv.refl ℝ (Space 2)) : Space 2 →L[ℝ] Space 2) 0 := by
  have g := gradient_analytic.differentiable (by simp)
  apply (g 0).hasFDerivAt.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  let x : Space 2 := 0
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v |>.const_add x
  have h := ((g _).hasFDerivAt.comp_hasDerivAt 0 hline).inner ℝ
    (hasDerivAt_const (0 : ℝ) w)
  simp only [Function.comp_def, zero_smul, add_zero, inner_zero_right, zero_add, first] at h
  have d (i : Fin 2) : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  have a := d 0
  have b := d 1
  have r := (a.pow 2).add (b.pow 2)
  have p := (((a.add (((a.pow 3).const_mul 4).mul b)).add
    ((a.const_mul 6).mul (b.pow 3))).sub ((b.pow 5).const_mul 6)).add
    ((a.const_mul 384).mul (r.pow 2))
  have q := ((((b.add (a.pow 4)).add (((a.pow 2).const_mul 9).mul (b.pow 2))).add
    ((b.pow 4).const_mul 10)).sub ((a.const_mul 30).mul (b.pow 4))).add
    ((b.const_mul 384).mul (r.pow 2))
  change inner ℝ (fderiv ℝ (gradient sextic) x v) w = inner ℝ v w
  apply h.unique
  refine ((p.mul_const (w 0)).add (q.mul_const (w 1))).congr_deriv ?_
  norm_num [x, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  ring

theorem inverse_gradient :
    ∃ P : Space 2 → Space 2, P 0 = 0 ∧ AnalyticAt ℝ P 0 ∧
      (∀ᶠ g in 𝓝 0, gradient sextic (P g) = g) ∧
      (∀ᶠ x in 𝓝 0, P (gradient sextic x) = x) := by
  have hc := gradient_analytic.contDiffAt (x := (0 : Space 2))
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hd := hc.hasStrictFDerivAt' gradient_origin hn
  let P := hc.localInverse gradient_origin hn
  have ha : AnalyticAt ℝ P (gradient sextic 0) := (hc.to_localInverse gradient_origin hn).analyticAt
  have he : P (gradient sextic 0) = 0 := hc.localInverse_apply_image gradient_origin hn
  have hr : ∀ᶠ g in 𝓝 (gradient sextic 0), gradient sextic (P g) = g := hd.eventually_right_inverse
  rw [stationary] at ha he hr
  exact ⟨P, he, ha, hr, hd.eventually_left_inverse⟩

end BFGS.Sextic
