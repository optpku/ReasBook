/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.ScalarModel

/-! # The former single-stage inequality fails already at k = 1

For the objective x ↦ (x-1)² + |x-1|³/6, the cost of replacing the
linearization by the true value at the old centre is larger than the
cubic correction. This is separate from the long-run rate obstruction.
-/

noncomputable section

namespace AcceleratedCubic.Excursion.Legacy

open scoped Gradient
open CubicComparison

def sample : ℝ → ℝ := objective 2 1

theorem between_center {s t ρ : ℝ} (hρ : 0 < ρ) (hs : s < 1)
    (hf : force (hessian sample s) ρ (s-t) = ∇ sample s) :
    s < t ∧ t < 1 := by
  rw [sample, force, second, grad, Real.norm_eq_abs, smul_eq_mul, ← add_mul] at hf
  have h₁ : 0 < 2 + |s - 1| + ρ * |s-t| := by positivity
  have h₂ : 0 < 2 + |s - 1| / 2 := by positivity
  constructor
  · by_contra! h
    exact (mul_neg_of_pos_of_neg h₂ (sub_neg.mpr hs)).not_ge
      (hf ▸ mul_nonneg h₁.le (sub_nonneg.mpr h))
  · by_contra! h
    have hlt : 2 + |s - 1|/2 < 2 + |s-1| + ρ * |s-t| := by
      linarith [abs_pos.mpr (sub_ne_zero.mpr hs.ne), mul_nonneg hρ.le (abs_nonneg (s-t))]
    have hu := mul_lt_mul_of_neg_right hlt (sub_neg.mpr hs)
    linarith only [hf,hu,mul_le_mul_of_nonneg_left (sub_le_sub_left h s) h₁.le]

theorem lower_gap {t : ℝ} (ht : t < 1) :
    t^2 ≤ sample 0 - sample t + ∇ sample t * t := by
  rw [sample, grad]
  norm_num [objective,powerDistance, Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ht)]
  nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht.le),sq_nonneg t]

theorem first_center (m : AcceleratedCubicNewtonMethod sample 1 0) : m.v 1 = 0 := by
  have hv : m.psi 1 (m.v 1) ≤ m.psi 1 0 :=
    m.psi_isMin (k := 1) le_rfl (Set.mem_univ _)
  rw [m.psi_one] at hv
  norm_num at hv
  by_contra hn
  exact (pow_pos (abs_pos.mpr hn) 3).not_ge hv

theorem first_segment (m : AcceleratedCubicNewtonMethod sample 1 0) :
    let s := acceleratedCubicNewtonInterpolationPoint m m.v 1
    0 ≤ s ∧ s < m 2 ∧ m 2 < 1 := by
  have hf := model_force m.step m.contDiff 0
  rw [← m.x_one] at hf
  have hx := between_center (by norm_num) (by norm_num) hf
  let s := acceleratedCubicNewtonInterpolationPoint m m.v 1
  have he : s = 1/4 * m 1 := by
    unfold s
    rw [acceleratedCubicNewtonInterpolationPoint_def, first_center]
    norm_num
  have hs : 0 ≤ s ∧ s < 1 := by constructor <;> linarith [hx.1,hx.2]
  have hn := model_force m.doubleStep m.contDiff s
  have ht : m.doubleStep s = m 2 := (m.x_succ 1 le_rfl).symm
  rw [ht] at hn
  exact ⟨hs.1, between_center (by norm_num) hs.2 hn⟩

theorem not_acceleratedCubicRegularization_surfaceResidual_le_stageDifference :
    ¬ (∀ {f : ℝ → ℝ} {L3 : NNReal} {x0 : ℝ}
    (method : AcceleratedCubicNewtonMethod f L3 x0)
    (_hf_conv : ConvexOn ℝ Set.univ f)
    (k : ℕ) (_hk : 1 ≤ k),
    acceleratedCubicNewtonWeight k *
        (f (method.v k) -
          (f (method (k + 1)) +
            inner ℝ (∇ f (method (k + 1)))
              (method.v (k + 1) - method (k + 1)))) -
      method.A (k + 1) *
        ((((2 : ℝ) * (L3 : ℝ)) / 3) *
          ‖acceleratedCubicNewtonInterpolationPoint method method.v k - method (k + 1)‖ ^ (3 : ℕ)) ≤
      method.psi k (method.v (k + 1)) - method.psi k (method.v k)) := by
  intro h
  obtain ⟨x,S,hr⟩ := orbit_exists (bound 2 1) (convex (by norm_num) _)
  obtain ⟨m,_⟩ := hr.realize (bound 2 1) (convex (by norm_num) _)
  have hc := h m (convex (by norm_num) _) 1 le_rfl
  obtain ⟨hs,ht,hu⟩ := first_segment m
  have hmin : m.psi (1+1) (m.v (1+1)) ≤ m.psi (1+1) 0 :=
    m.psi_isMin (by decide : 1 ≤ 1+1) (Set.mem_univ _)
  rw [m.psi_succ (k := 1) le_rfl] at hmin
  rw [first_center, m.A_succ 1 le_rfl, m.A_one] at hc
  let s := acceleratedCubicNewtonInterpolationPoint m m.v 1
  have he : ‖s - m 2‖^3 ≤ (m 2)^2 := by
    rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht), neg_sub]
    have hp := hs.trans ht.le
    exact (pow_le_pow_left₀ (sub_nonneg.mpr ht.le) (sub_le_self (m 2) hs) 3).trans
      (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hu.le)
  have hgap := lower_gap hu
  have hp := sq_pos_of_pos (hs.trans_lt ht)
  norm_num only [acceleratedCubicNewtonWeight_def, Nat.cast_one, NNReal.coe_one,
    Real.inner_apply, Nat.reduceAdd] at hc hmin
  unfold s at he
  unfold sample at hgap
  linarith only [hc,hmin,he,hgap,hp]

end AcceleratedCubic.Excursion.Legacy
