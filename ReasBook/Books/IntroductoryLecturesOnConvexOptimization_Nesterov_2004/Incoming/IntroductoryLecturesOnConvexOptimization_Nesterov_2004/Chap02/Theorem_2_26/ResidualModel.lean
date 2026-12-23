/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_26

/-! # A scalar test for the three historical residual inequalities

The gradient is the projection onto [-1/30,1]. We use the original
type-I recurrence with L = 1 and start at 199/20.
-/

noncomputable section
namespace TypeIResidual

open scoped Gradient MinGradientNormAlongIterates Topology
open Filter Set

def c : ℝ := 1/30
def start : ℝ := 199/20
def clip (t : ℝ) := max (-c) (min t 1)
def F (t : ℝ) := clip t * t - clip t ^ 2 / 2

theorem clip_lip : LipschitzWith 1 clip :=
  ((LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min_const 1).const_max (-c)

theorem clip_pos {t : ℝ} (ht : 1 ≤ t) : clip t = 1 := by
  rw [clip, min_eq_right ht, max_eq_right (by norm_num [c])]

theorem clip_neg {t : ℝ} (ht : t ≤ -c) : clip t = -c := by
  exact max_eq_left ((min_le_left t 1).trans ht)

theorem bounds (x : ℝ) : -c ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left _ _,max_le (by norm_num [c]) (min_le_right _ _)⟩

theorem projection {s : ℝ} (hs : -c ≤ s ∧ s ≤ 1) (x : ℝ) :
    (s-clip x) * (x-clip x) ≤ 0 := by
  rcases le_total x (-c) with h | h
  · rw [clip_neg h]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1) (sub_nonpos.mpr h)
  rcases le_total 1 x with h' | h'
  · rw [clip_pos h']
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (sub_nonneg.mpr h')
  rw [show clip x = x by rw [clip, min_eq_left h',max_eq_right h], sub_self, mul_zero]

theorem affine {s : ℝ} (hs : -c ≤ s ∧ s ≤ 1) (t : ℝ) :
    s*t - s^2/2 ≤ F t := by
  unfold F
  nlinarith only [projection hs t, sq_nonneg (s-clip t)]

theorem minimum : IsMinOn F univ 0 := by
  intro t _
  change F 0 ≤ F t
  have hu := affine (s := 0) (by norm_num [c]) t
  norm_num [F, clip, c] at hu ⊢
  exact hu

theorem deriv (x : ℝ) : HasDerivAt F (clip x) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  have ht' : |t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  change ‖F (x+t) - F x - t * clip x‖ ≤ ε * ‖t‖
  have hl : 0 ≤ F (x+t) - F x - t * clip x := by
    have h := affine (bounds x) (x+t)
    unfold F at h ⊢
    linarith only [h]
  rw [Real.norm_eq_abs, abs_of_nonneg hl, Real.norm_eq_abs]
  have hu : F (x+t) - F x - t * clip x ≤ t^2/2 := by
    unfold F
    nlinarith only [projection (bounds (x+t)) x, sq_nonneg (clip (x+t)-clip x-t)]
  nlinarith only [hu, sq_nonneg t, sq_abs t, mul_le_mul_of_nonneg_right ht'.le (abs_nonneg t)]

theorem grad (x : ℝ) : ∇ F x = clip x := (deriv x).hasGradientAt'.gradient

theorem has_grad (x : ℝ) : HasGradientAt F (∇ F x) x := by
  rw [grad]
  exact (deriv x).hasGradientAt'

theorem lip : LipschitzWith 1 (∇ F) := by
  rw [show ∇ F = clip from funext grad]
  exact clip_lip

theorem convex : ConvexOn ℝ univ F := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let d := clip (a*x + b*y)
  have hx : d*x-d^2/2 ≤ F x := affine (bounds _) x
  have hy : d*y-d^2/2 ≤ F y := affine (bounds _) y
  change d*(a*x+b*y)-d^2/2 ≤ a*F x + b*F y
  linear_combination a * hx + b * hy + d^2/2 * hab

def A := monotoneConstantStepSchemeIAAlpha F 1 start
def X := monotoneConstantStepSchemeIAX F 1 start
def Y := monotoneConstantStepSchemeIAY F 1 start
def V := monotoneConstantStepSchemeIAV F 1 start
def Γ := monotoneConstantStepSchemeIAGamma F 1 start
def trial (n : ℕ) := monotoneConstantStepSchemeIAXHat F 1 start (n+1)

def run := monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme F 1 start
  (by norm_num) has_grad lip

theorem alpha_mem (n : ℕ) : A n ∈ Ioo (0 : ℝ) 1 := run.alpha_mem_Ioo n

theorem alpha_eq (n : ℕ) : A n ^ 2 = (1 - A n) * Γ n := by
  have h : ((1:NNReal) : ℝ) * A n ^ 2 = (1-A n)*Γ n + A n * 0 := run.alpha_equation n
  simpa using h

theorem gamma_next (n : ℕ) : Γ (n+1) = A n ^ 2 := by
  change ((1:NNReal) : ℝ) * A n ^ 2 = _
  norm_num

theorem y_eq (n : ℕ) : Y n = A n * V n + (1 - A n) * X n := by
  have h : Y n = (1/Γ n) • ((A n * Γ n) • V n + Γ (n+1) • X n) := rfl
  have hγ : Γ n ≠ 0 := by
    have he := alpha_eq n
    intro hz
    rw [hz, mul_zero] at he
    exact (pow_ne_zero 2 (alpha_mem n).1.ne') he
  rw [h, gamma_next, alpha_eq]
  simp only [smul_eq_mul]
  field_simp

theorem v_next (n : ℕ) : V (n+1) = V n - clip (Y n) / A n := by
  have h : V (n+1) = (1/Γ (n+1)) • (((1-A n)*Γ n) • V n - A n • ∇ F (Y n)) := rfl
  rw [h, gamma_next, ← alpha_eq, grad]
  simp only [smul_eq_mul]
  have ha := (alpha_mem n).1
  field_simp

theorem trial_eq (n : ℕ) : trial n = Y n - clip (Y n) := by
  change Y n - (1/((1:NNReal):ℝ)) • ∇ F (Y n) = _
  rw [grad]
  simp

theorem x_next (n : ℕ) :
    X (n+1) = if F (X n) ≤ F (trial n) then X n - clip (X n)
      else trial n - clip (trial n) := by
  unfold X trial
  rw [monotoneConstantStepSchemeIAX_succ,monotoneConstantStepSchemeIAYHat_eq_if,grad]
  split <;> simp

end TypeIResidual
