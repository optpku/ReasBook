/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10.InitialDistance
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_7_2
import ReasLib.Optimization.LineSearch
/-!
# The original exact line search in the proof of Proposition 4.4.10

The first Newton direction at (1,0) is (2,1). Its minimizing step length is
2/5. The next direction takes the method to the origin, which is stationary.
The first positive gap disproves the proposed quartic bound even though
every step minimizes along its search ray.
-/

noncomputable section

namespace CubicRadius.Original

open scoped Gradient
open NewtonSystem Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def searchDirection {φ : E → ℝ} {x0 : E} (method : DampedNewton.Method φ x0)
    (k : ℕ) : E :=
  (((fderiv ℝ (∇ φ) (method.x k : E)).toContinuousLinearEquivOfDetNeZero
    (method.x k).property).symm (∇ φ (method k)))

structure ModifiedNewtonMethod (φ : E → ℝ) (x0 : E) where
  toMethod : DampedNewton.Method φ x0
  exactLineSearch :
    SatisfiesExactLineSearchAlong φ toMethod (searchDirection toMethod) toMethod.stepSize

instance {φ : E → ℝ} {x0 : E} :
    CoeFun (ModifiedNewtonMethod φ x0) (fun _ ↦ ℕ → E) where
  coe method := method.toMethod

def modifiedNewtonShiftedNormalizedGap
    {φ : E → ℝ} {σ : ℝ} {L : NNReal} {x0 xStar : E}
    (method : ModifiedNewtonMethod φ x0) : ℕ → ℝ :=
  fun j ↦ (((2 : ℝ) * (L : ℝ) ^ 2) / σ ^ 3) * (φ (method (j + 1)) - φ xStar)

private def f := cost 0 (8/3) 1
private def p : Plane := !₂[1/5, -2/5]
private def d : Plane := !₂[2, 1]

private theorem strong : StrongConvexOn univ 1 f :=
  strong_obj _ _ _ _ le_rfl (by norm_num)

private theorem minimum : IsMinOn f univ 0 :=
  zero_min _ _ _ _ le_rfl (by norm_num)

private theorem smooth : f ∈ C22[1000] := by
  apply smooth_obj _ _ _ _ le_rfl (by norm_num) (by simp) _ (by norm_num)
  apply le_of_sq_le_sq _ (by norm_num)
  norm_num [norm_pair]

private theorem gap : f p - f 0 = 1/10 := by
  norm_num [f, cost, objective, norm_pair, diff, ramp, p]

private def point : ℕ → Plane
  | 0 => axis
  | 1 => p
  | _ + 2 => 0

private def length : ℕ → ℝ
  | 0 => 2/5
  | _ + 1 => 1

private theorem curvature (k : ℕ) :
    hessian f (point k) = ContinuousLinearMap.id ℝ Plane := by
  ext v : 1
  change hessian f (point k) v = v
  match k with
  | 0 => simp [f, point, start_hess]
  | 1 => norm_num [f, point, cost, hess_obj, p, diff, bend]
  | k+2 => norm_num [f, point, cost, hess_obj, diff, bend]

private theorem initial : ∇ f axis = d := by
  have h := start_grad 0 (8/3) 1 (Y := 1/2) (by norm_num)
  ext i
  fin_cases i
  · change ∇ (cost 0 (8/3) 1) axis 0 = (2:ℝ)
    rw [h.1]
    norm_num
  · change ∇ (cost 0 (8/3) 1) axis 1 = (1:ℝ)
    rw [h.2]
    norm_num

private theorem step₀ : axis - (2/5:ℝ) • d = p := by
  ext i
  fin_cases i <;> norm_num [axis, p, d]

private theorem step (k : ℕ) : point (k+1) = point k - length k • ∇ f (point k) := by
  match k with
  | 0 => simp [point, length, initial, step₀]
  | 1 => norm_num [f, point, length, cost, grad_obj, p, diff, slope]
  | k+2 => norm_num [f, point, length, cost, grad_obj, diff, slope]

private def iter (k : ℕ) : AdmissiblePoint (∇ f) := ⟨point k, by
  change (hessian f (point k)).det ≠ 0
  rw [curvature]
  change (LinearMap.id : Plane →ₗ[ℝ] Plane).det ≠ 0
  simp⟩

private theorem direction (k : ℕ) :
    ((fderiv ℝ (∇ f) (iter k : Plane)).toContinuousLinearEquivOfDetNeZero
      (iter k).property).symm (∇ f (point k)) = ∇ f (point k) := by
  apply ((fderiv ℝ (∇ f) (iter k : Plane)).toContinuousLinearEquivOfDetNeZero
    (iter k).property).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change _ = hessian f (point k) (∇ f (point k))
  rw [curvature]
  rfl

private def orbit : DampedNewton.Method f axis where
  x := iter
  x_zero := rfl
  stepSize := length
  stepSize_pos := by rintro (_|k) <;> norm_num [length]
  step_eq := by
    intro k
    rw [DampedNewton.step_def]
    exact (step k).trans (congrArg (fun v => point k - length k • v) (direction k).symm)

private theorem along (h : ℝ) : f p ≤ f (axis - h • d) := by
  have a := strong.quadratic_growth_of_isMinOn_of_mem (mem_univ _) minimum
    (axis - h • d) (mem_univ _)
  rw [sub_zero, norm_pair] at a
  norm_num [d] at a ⊢
  nlinarith only [a, gap, sq_nonneg (h - 2/5)]

private def method : ModifiedNewtonMethod f axis where
  toMethod := orbit
  exactLineSearch := by
    intro k
    refine ⟨(orbit.stepSize_pos k).le, ?_⟩
    intro h _
    change f (point k - length k • searchDirection orbit k) ≤
      f (point k - h • searchDirection orbit k)
    rw [show searchDirection orbit k = ∇ f (point k) from direction k, ← step]
    cases k with
    | zero => simp only [point, initial]; exact along h
    | succ k => exact minimum (mem_univ _)

/-- The auxiliary estimate at the original line 5124 is already false for
a method reaching the optimum after two exact searches. -/
theorem not_modifiedNewton_initial_specialized_lineMapSurface_le_budgetQuartic :
    ¬ ∀ {φ : Plane → ℝ} {σ : ℝ} {L : NNReal} {x0 xStar : Plane},
      0 < σ → StrongConvexOn univ σ φ → φ ∈ C22[L] → IsMinOn φ univ xStar →
      ∀ m : ModifiedNewtonMethod φ x0,
      1 ≤ modifiedNewtonCharacteristicQuantity σ L x0 xStar →
      modifiedNewtonShiftedNormalizedGap (σ := σ) (L := L) (xStar := xStar) m 0 ≤
        ((21 / 20 : ℝ) * Real.sqrt (modifiedNewtonCharacteristicQuantity σ L x0 xStar)) ^ 4 := by
  intro h
  have hx : modifiedNewtonCharacteristicQuantity (1/10) 1000 axis 0 = 10000 := by norm_num
  have hc := h (σ := 1/10) (by norm_num) (strong.mono (by norm_num))
    smooth minimum method (by rw [hx]; norm_num)
  change 2 * ((1000 : NNReal) : ℝ) ^ 2 / (1/10)^3 * (f p - f 0) ≤ _ at hc
  rw [gap, hx, show Real.sqrt 10000 = 100 from by norm_num] at hc
  norm_num at hc

end CubicRadius.Original
