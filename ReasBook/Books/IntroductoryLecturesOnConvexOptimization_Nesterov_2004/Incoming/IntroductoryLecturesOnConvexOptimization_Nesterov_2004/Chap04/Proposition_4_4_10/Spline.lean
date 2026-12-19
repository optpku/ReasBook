/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Convex.HessianLowerBound
import ReasLib.Analysis.Convex.Optimality
import ReasLib.Analysis.Calculus.TruncatedCubic
import Mathlib.Tactic

/-!
# A pair of convex cubic splines for the radius example

The first spline has linearly growing curvature on the positive ray.
The second has a triangular second derivative supported on [1/2, 1].
-/

noncomputable section

namespace CubicRadius

open scoped Gradient
open Set

def ramp (t : ℝ) : ℝ := max t 0 ^ 3
def slope (t : ℝ) : ℝ := 3 * max t 0 ^ 2
def bend (t : ℝ) : ℝ := 6 * max t 0

theorem ramp' (t : ℝ) : HasDerivAt ramp (slope t) t :=
  Real.hasDerivAt_max_zero_cube t

theorem slope' (t : ℝ) : HasDerivAt slope (bend t) t :=
  Real.hasDerivAt_max_zero_cube_deriv t

def diff (f : ℝ → ℝ) (t : ℝ) := f (t - 1/2) - 2 * f (t - 3/4) + f (t - 1)

theorem diff_deriv {f g : ℝ → ℝ} (h : ∀ u, HasDerivAt f (g u) u) (t : ℝ) :
    HasDerivAt (diff f) (diff g t) t := by
  have hp (a : ℝ) : HasDerivAt (fun u => f (u - a)) (g (t-a)) t := by
    simpa only [Function.comp_def, mul_one] using (h (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
  exact ((hp (1/2)).sub ((hp (3/4)).const_mul 2)).add (hp 1)

theorem diff_bend_nonneg (t : ℝ) : 0 ≤ diff bend t := by
  unfold diff bend
  rcases le_total (t - 3 / 4) 0 with h|h
  · rw [max_eq_right h]
    linarith [le_max_right (t - 1/2) 0, le_max_right (t-1) 0]
  · rw [max_eq_left h]
    linarith [le_max_left (t - 1/2) 0, le_max_left (t-1) 0]

theorem bend_lip (t u : ℝ) : |bend t - bend u| ≤ 6 * |t - u| := by
  unfold bend
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<6)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa using abs_max_sub_max_le_max t 0 u 0

theorem diff_lip (t u : ℝ) : |diff bend t - diff bend u| ≤ 24 * |t - u| := by
  have h (a : ℝ) : |bend (t-a) - bend (u-a)| ≤ 6 * |t-u| := by
    simpa using bend_lip (t-a) (u-a)
  unfold diff
  rw [abs_le]
  have h₁ := abs_le.mp (h (1/2))
  have h₂ := abs_le.mp (h (3/4))
  have h₃ := abs_le.mp (h 1)
  constructor <;> linarith


abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable (A B : ℝ) (a b : Plane)

def objective (x : Plane) :=
  ‖x‖^2 / 2 + A * ramp (inner ℝ a x) + B * diff ramp (inner ℝ b x)

private theorem ridge_grad {f : ℝ → ℝ} {d : ℝ} {x : Plane}
    (h : HasDerivAt f d (inner ℝ a x)) :
    HasGradientAt (fun y => A * f (inner ℝ a y)) ((A * d) • a) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact ((h.const_mul A).comp_hasFDerivAt x ((InnerProductSpace.toDual ℝ Plane a).hasFDerivAt))

theorem grad_obj (x : Plane) :
    ∇ (objective A B a b) x = x + (A * slope (inner ℝ a x)) • a +
      (B * diff slope (inner ℝ b x)) • b :=
  (((hasGradientAt_half_squared_norm_div_two x).add
    (ridge_grad A a (ramp' _))).add (ridge_grad B b (diff_deriv ramp' _))).gradient

private theorem ridge_hess {g : ℝ → ℝ} {d : ℝ} {x : Plane}
    (h : HasDerivAt g d (inner ℝ a x)) :
    HasFDerivAt (fun y => (A * g (inner ℝ a y)) • a)
      (((A * d) • InnerProductSpace.toDual ℝ Plane a).smulRight a) x :=
  ((h.const_mul A).comp_hasFDerivAt x ((InnerProductSpace.toDual ℝ Plane a).hasFDerivAt)).smul_const a

theorem hess_obj (x v : Plane) :
    hessian (objective A B a b) x v = v + (A * bend (inner ℝ a x) * inner ℝ a v) • a +
      (B * diff bend (inner ℝ b x) * inner ℝ b v) • b := by
  rw [hessian, show ∇ (objective A B a b) = _ from funext (grad_obj A B a b)]
  have h := (((hasFDerivAt_id (𝕜 := ℝ) x).add
    (ridge_hess A a (x := x) (slope' _))).add (ridge_hess B b (x := x) (diff_deriv slope' _)))
  exact congrArg (fun T : Plane →L[ℝ] Plane => T v) h.fderiv

private theorem cd_ridge {g d : ℝ → ℝ} (h : ∀ x, HasDerivAt g (d x) x)
    (hc : Continuous d) :
    ContDiff ℝ 1 (fun x : Plane => (A * g (inner ℝ a x)) • a) := by
  have hd : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun u => (h u).differentiableAt, (show deriv g = d from funext fun u => (h u).deriv).symm ▸ hc⟩
  exact (contDiff_const.mul
    (hd.comp (InnerProductSpace.toDual ℝ Plane a).contDiff)).smul contDiff_const

theorem cd_obj : ContDiff ℝ 2 (objective A B a b) := by
  have hc : ContDiff ℝ 1 (∇ (objective A B a b)) := by
    rw [show ∇ (objective A B a b) = _ from funext (grad_obj A B a b)]
    exact (contDiff_id.add (cd_ridge A a slope' (by unfold bend; fun_prop))).add
      (cd_ridge B b (diff_deriv slope') (by unfold diff bend; fun_prop))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨?_, by simp, ?_⟩
  · intro x
    exact (((hasGradientAt_half_squared_norm_div_two x).add
      (ridge_grad A a (ramp' _))).add (ridge_grad B b (diff_deriv ramp' _))).differentiableAt
  · have he : fderiv ℝ (objective A B a b) =
        (InnerProductSpace.toDual ℝ Plane) ∘ (∇ (objective A B a b)) := by
      ext x y
      simp [gradient]
    rw [he]
    exact (InnerProductSpace.toDual ℝ Plane).contDiff.comp hc

theorem qform (x h : Plane) :
    inner ℝ (hessian (objective A B a b) x h) h =
      ‖h‖^2 + A * bend (inner ℝ a x) * (inner ℝ a h)^2 +
        B * diff bend (inner ℝ b x) * (inner ℝ b h)^2 := by
  rw [hess_obj, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

theorem strong_obj (hA : 0 ≤ A) (hB : 0 ≤ B) :
    StrongConvexOn Set.univ 1 (objective A B a b) := by
  apply ContDiff.strongConvexOn_of_hessian_lower_bound _ _ (cd_obj A B a b)
  intro x v
  change 1 * ‖v‖^2 ≤ inner ℝ (hessian _ _ v) v
  rw [qform, one_mul]
  have h₁ := diff_bend_nonneg (inner ℝ b x)
  have h₂ : 0 ≤ bend (inner ℝ a x) := mul_nonneg (by norm_num) (le_max_right _ _)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem zero_min (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IsMinOn (objective A B a b) Set.univ 0 := by
  apply ((strong_obj A B a b hA hB).convexOn fun _ => by positivity).isMinOn_univ_of_gradient_eq_zero
    ((cd_obj A B a b).differentiable (by norm_num) _)
  norm_num [grad_obj, slope, diff]


private theorem ridge_lip {d : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ s t, |d s - d t| ≤ C * |s-t|) (hA : 0 ≤ A) (ha : ‖a‖ ≤ 2)
    (x y v : Plane) :
    |A * (d (inner ℝ a x) - d (inner ℝ a y)) * (inner ℝ a v)^2| ≤
      8 * C * A * ‖x-y‖ * ‖v‖^2 := by
  have hi (z : Plane) : |inner ℝ a z| ≤ 2 * ‖z‖ :=
    (abs_real_inner_le_norm a z).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have ht := hd (inner ℝ a x) (inner ℝ a y)
  rw [← inner_sub_right] at ht
  rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left (hi _) hC)) hA)
    (pow_le_pow_left₀ (abs_nonneg _) (hi v) 2) (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem smooth_obj {L : NNReal} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) (hL : 48 * A + 192 * B ≤ (L : ℝ)) :
    objective A B a b ∈ C22[L] := by
  apply HasLipschitzContinuousHessian.of_contDiff_two_of_hessian_quadratic_sub_le
    (cd_obj A B a b)
  intro x y v
  rw [sub_apply, inner_sub_left, qform, qform,
    show ‖v‖^2 + A * bend (inner ℝ a x) * (inner ℝ a v)^2 +
        B * diff bend (inner ℝ b x) * (inner ℝ b v)^2 -
        (‖v‖^2 + A * bend (inner ℝ a y) * (inner ℝ a v)^2 +
          B * diff bend (inner ℝ b y) * (inner ℝ b v)^2) =
      A * (bend (inner ℝ a x) - bend (inner ℝ a y)) * (inner ℝ a v)^2 +
        B * (diff bend (inner ℝ b x) - diff bend (inner ℝ b y)) * (inner ℝ b v)^2 by ring]
  refine (abs_add_le _ _).trans ((add_le_add
    (ridge_lip A a (by norm_num) bend_lip hA ha x y v)
    (ridge_lip B b (by norm_num) diff_lip hB hb x y v)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ ‖x-y‖ * ‖v‖^2 by positivity)]

end CubicRadius
