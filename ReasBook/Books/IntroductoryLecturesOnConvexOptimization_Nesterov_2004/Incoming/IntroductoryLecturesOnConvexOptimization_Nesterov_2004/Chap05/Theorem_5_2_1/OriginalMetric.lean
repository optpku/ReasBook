/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_3
import ReasLib.Analysis.Convex.SelfConcordance.Affine

/-! # The distance in (5.2.5) cannot use the Hessian at the current iterate -/

noncomputable section
namespace NewtonDecrement.Original

open Set
open scoped Gradient HessianLocalNorm SelfConcordantAuxiliaryFunction Topology

def objective (x : ℝ) := x + -Real.log x

abbrev domain := Ioi (0 : ℝ)
def center : domain := ⟨1, show (0:ℝ) < 1 from zero_lt_one⟩

local instance : IsSelfConcordantOnWith domain 1 objective := by
  have h := IsSelfConcordantOnWith.iff_canonical.mp
    negLog_isSelfConcordantBarrierOnWith_nonnegativeRay.toIsStandardSelfConcordantOn
  exact IsSelfConcordantOnWith.iff_canonical.mpr (by
    simpa [Real.inner_apply] using! h.add_inner 1)

theorem minimum : IsMinOn objective domain (center : ℝ) := by
  intro x hx
  change (1 : ℝ) + -Real.log 1 ≤ x + -Real.log x
  rw [Real.log_one]
  linarith [Real.log_le_sub_one_of_pos (show 0 < x from hx)]

theorem norm_formula {x : ℝ} (hx : 0 < x) (d : ℝ) :
    ‖d‖[objective; x] = |d| / x := by
  have he : ∇ objective =ᶠ[𝓝 x] (fun y => 1 + ∇ (fun z : ℝ => -Real.log z) y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    unfold objective
    rw [gradient_add (f := fun z : ℝ => z) (g := fun z : ℝ => -Real.log z)
      (differentiableAt_id : DifferentiableAt ℝ (fun z : ℝ => z) y)
      (Real.differentiableAt_log (ne_of_gt hy)).neg, gradient_eq_deriv']
    simp
  rw [← ConvexAnalysis.negLog_hessianLocalNorm_eq_abs_div (show x ∈ Ioi 0 from hx)]
  unfold ConvexAnalysis.hessianLocalNorm hessian
  rw [he.fderiv_eq, fderiv_const_add]

theorem not_suboptimality_lower_bound_of_minimizerDistance_lt_inv
     :
    ¬ (∀ {dom : Set ℝ} {Mf : NNReal} {f : ℝ → ℝ}
      [IsSelfConcordantOnWith dom Mf f]
      {x : ℝ} (xStar : dom) (_hx : x ∈ dom) (_hmin : IsMinOn f dom (xStar : ℝ))
    (_hr : ‖x - xStar‖[f; x] < 1 / (Mf : ℝ)),
    let r := ‖x - xStar‖[f; x]
    let tω := selfConcordantOmegaArg Mf r
      (neg_one_lt_mf_mul_of_nonneg (hessianLocalNorm_nonneg f x (x - xStar)))
    ω tω ≤ (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar)) := by
  intro h
  have he : ‖(2/3 : ℝ) - center‖[objective; 2/3] = (1:ℝ)/2 := by
    rw [norm_formula (by norm_num)]
    norm_num [center]
  have hr : ‖(2/3 : ℝ) - center‖[objective; 2/3] < 1 / ((1:NNReal) : ℝ) := by
    rw [he]; norm_num
  have hu := h (f := objective) center (show (2/3 : ℝ) ∈ domain by norm_num [domain]) minimum hr
  simp only [selfConcordantOmega, selfConcordantOmegaArg, he, NNReal.coe_one, one_mul] at hu
  simp only [objective, center, Real.log_one] at hu
  rw [show (1:ℝ) + 1/2 = 3/2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)] at hu
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

theorem not_suboptimality_upper_bound_of_minimizerDistance_lt_inv
     :
    ¬ (∀ {dom : Set ℝ} {Mf : NNReal} {f : ℝ → ℝ}
      [IsSelfConcordantOnWith dom Mf f]
      {x : ℝ} (xStar : dom) (_hx : x ∈ dom) (_hmin : IsMinOn f dom (xStar : ℝ))
    (hr : ‖x - xStar‖[f; x] < 1 / (Mf : ℝ)),
    let r := ‖x - xStar‖[f; x]
    let τω := selfConcordantOmegaStarArg Mf r (mf_mul_lt_one_of_lt_inv hr)
    (Mf : ℝ) ^ (2 : ℕ) * (f x - f xStar) ≤ ω_* τω) := by
  intro h
  have he : ‖(2:ℝ) - center‖[objective; 2] = (1:ℝ)/2 := by
    rw [norm_formula (by norm_num)]
    norm_num [center]
  have hr : ‖(2:ℝ) - center‖[objective; 2] < 1 / ((1:NNReal) : ℝ) := by
    rw [he]; norm_num
  have hu := h (f := objective) center (show (2 : ℝ) ∈ domain by norm_num [domain]) minimum hr
  simp only [selfConcordantOmegaStar, selfConcordantOmegaStarArg, he, NNReal.coe_one, one_mul] at hu
  simp only [objective, center, Real.log_one] at hu
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_one] at hu
  linarith [Real.log_two_lt_d9]

end NewtonDecrement.Original
