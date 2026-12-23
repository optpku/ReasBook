/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_3_1_4

/-!
# A scalar barrier with an explicit solution for every linear tilt

Use the interval (-1,1) to isolate the role of the initial iterate and
of the penalty schedule in two original barrier subgradient arguments.
-/

noncomputable section
open Set Filter
open scoped Gradient Topology
namespace IntervalTilt

def P := Ioo (-1:ℝ) 1
def F (x : ℝ) := -Real.log (1-x^2)
def H (x : ℝ) := 2 * (1+x^2) / (1-x^2)^2

theorem slack {x : ℝ} : 0 < 1-x^2 ↔ x ∈ P := by
  rw [P, mem_Ioo]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h₁,h₂⟩
    nlinarith

theorem barrier : IsSelfConcordantBarrierOnWith P 1 F := by
  let A : ℝ →L[ℝ] ℝ := (2:ℝ) • (1 : ℝ →L[ℝ] ℝ)
  have hA : ∀ x, 0 ≤ inner ℝ x (A x) := by
    intro x
    simp [A]
    nlinarith [sq_nonneg x]
  have he : (fun x : ℝ => 1 + inner ℝ 0 x - (1/2:ℝ) * inner ℝ (A x) x) =
      fun x => 1-x^2 := by
    funext x
    simp [A]
    ring
  have he' (x : ℝ) := congrFun he x
  have hd : P = {x : ℝ | 0 < 1 + inner ℝ 0 x - (1/2:ℝ) * inner ℝ (A x) x} := by
    ext x
    exact (slack.symm.trans (by rw [mem_setOf_eq, he']))
  have hf : F = (fun x : ℝ => -Real.log (1 + inner ℝ 0 x - (1/2:ℝ) * inner ℝ (A x) x)) := by
    funext x
    rw [he']
    rfl
  rw [hd, hf]
  exact negLog_concaveQuadratic_isSelfConcordantBarrierOnWith 1 0 A hA

theorem grad {x : ℝ} (hx : x ∈ P) : ∇ F x = 2*x/(1-x^2) := by
  have hn := (slack.mpr hx).ne'
  have hd := ((((hasDerivAt_id' x).pow 2).const_sub (1:ℝ)).log hn).neg
  rw [gradient_eq_deriv']
  change deriv (fun t : ℝ => -Real.log (1-t^2)) x = _
  exact hd.deriv.trans (by norm_num; ring)

theorem curvature {x : ℝ} (hx : x ∈ P) :
    hessian F x = H x • (1 : ℝ →L[ℝ] ℝ) := by
  have hn := (slack.mpr hx).ne'
  have he : ∇ F =ᶠ[𝓝 x] (fun y : ℝ => 2*y/(1-y^2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (-1:ℝ) 1 from hx)] with y hy
    exact grad hy
  have hd : HasDerivAt (fun y : ℝ => 2*y/(1-y^2)) (H x) x := by
    have h := ((hasDerivAt_id' x).const_mul (2:ℝ)).div
      (((hasDerivAt_id' x).pow 2).const_sub (1:ℝ)) hn
    refine h.congr_deriv ?_
    norm_num [H]
    ring
  unfold hessian
  rw [he.fderiv_eq, hd.hasFDerivAt.fderiv]
  ext
  simp

theorem H_pos {x : ℝ} (hx : x ∈ P) : 0 < H x := by
  have hp := slack.mpr hx
  unfold H
  positivity

theorem pd : HasPositiveDefiniteHessianOn P F := by
  constructor
  · intro x hx
    rw [curvature hx]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg (H_pos hx).le
  · intro x hx u hu
    rw [curvature hx, Real.inner_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
    nlinarith only [mul_pos (H_pos hx) (sq_pos_of_ne_zero hu)]

theorem inverse {x : ℝ} (hx : x ∈ P) :
    (hessian F x).inverse = (H x)⁻¹ • (1 : ℝ →L[ℝ] ℝ) := by
  have hh := H_pos hx
  rw [curvature hx]
  apply ContinuousLinearMap.inverse_eq
  · apply ContinuousLinearMap.ext
    intro u
    simp [hh.ne']
  · apply ContinuousLinearMap.ext
    intro u
    simp [hh.ne']

/-- This formula is regular even when the tilt vanishes. -/
def solve (b t : ℝ) := t / (b + Real.sqrt (b^2+t^2))

theorem solve_mem {b : ℝ} (hb : 0 < b) (t : ℝ) : solve b t ∈ P := by
  have hr := Real.sq_sqrt (by positivity : 0 ≤ b^2+t^2)
  have hs := Real.sqrt_nonneg (b^2+t^2)
  rw [P, mem_Ioo, solve, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem solve_eq {b : ℝ} (hb : 0 < b) (t : ℝ) :
    t * (1 - (solve b t)^2) = b * (2 * solve b t) := by
  have hr := Real.sq_sqrt (by positivity : 0 ≤ b^2+t^2)
  unfold solve
  field_simp
  nlinarith only [congrArg (t * ·) hr]

def pick (b : {b : ℝ // 0 < b}) (s : StrongDual ℝ ℝ) : P :=
  ⟨solve b (s 1), solve_mem b.2 _⟩

theorem score (b : {b : ℝ // 0 < b}) (s : StrongDual ℝ ℝ)
    {x y : ℝ} (hx : x ∈ P) (hy : y ∈ P) (he : s 1 * (1-x^2) = (b : ℝ) * (2*x))
    (hne : x ≠ y) : s y - (b : ℝ) * F y < s x - (b : ℝ) * F x := by
  have hx' := slack.mpr hx
  have hy' := slack.mpr hy
  have hs (u : ℝ) : s u = u * s 1 := by simpa using map_smul s u (1:ℝ)
  have hl := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne', le_sub_iff_add_le, le_div_iff₀ hx'] at hl
  unfold F
  rw [hs y, hs x]
  apply lt_of_mul_lt_mul_right _ hx'.le
  linarith only [mul_le_mul_of_nonneg_left hl b.2.le, congrArg ((y-x) * ·) he,
    mul_pos b.2 (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]

theorem active (b : {b : ℝ // 0 < b}) (s : StrongDual ℝ ℝ) :
    (pick b s : ℝ) ∈ Argmaxβ P F b s := by
  rw [argmaxBeta_iff_score]
  refine ⟨(pick b s).2, ?_⟩
  intro y hy
  by_cases he : (pick b s : ℝ) = y
  · rw [he]
  exact (score b s (pick b s).2 hy (solve_eq b.2 _) he).le

theorem unique (b : {b : ℝ // 0 < b}) (s : StrongDual ℝ ℝ) {y : ℝ}
    (h : y ∈ Argmaxβ P F b s) : y = (pick b s : ℝ) := by
  rw [argmaxBeta_iff_score] at h
  by_contra hn
  exact (not_le_of_gt (score b s (pick b s).2 h.1 (solve_eq b.2 _) (Ne.symm hn)))
    (h.2 _ (pick b s).2)

end IntervalTilt
