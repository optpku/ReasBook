/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_7_1
import ReasLib.Optimization.Algorithms.Newton.UnitBall

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Example_1_7_3.lean
For the scalar equation `φ(t) = t / √(1 + t²) = 0`, the Newton update is `t ↦ -t³`.
The iterates starting from `t₀` satisfy `|t_k| = |t₀|^(3^k)`. The method converges
cubically to zero if `|t₀| < 1`, repeats after two steps if `t₀ = ±1`, and diverges
in magnitude if `|t₀| > 1`.
-/
#check (_root_.NewtonSystem.UnitBall.abs_orbit_eq_pow : ∀ (t0 : ℝ) (k : ℕ),
  |NewtonSystem.UnitBall.orbit t0 k| = |t0| ^ (3 ^ k))

#check (_root_.Real.divSqrtOneAddSq : ℝ → ℝ)

#check (_root_.Real.hasDerivAt_divSqrtOneAddSq : ∀ x : ℝ,
  HasDerivAt Real.divSqrtOneAddSq ((Real.sqrt (1 + x ^ (2 : ℕ)))⁻¹ ^ (3 : ℕ)) x)

#check (_root_.Real.deriv_divSqrtOneAddSq : ∀ t : ℝ,
  deriv Real.divSqrtOneAddSq t = 1 / (Real.sqrt (1 + t ^ (2 : ℕ)) ^ (3 : ℕ)))

#check (_root_.Real.deriv_divSqrtOneAddSq_ne_zero : ∀ t : ℝ,
  deriv Real.divSqrtOneAddSq t ≠ 0)

#check (_root_.NewtonSystem.UnitBall.step : ℝ → ℝ)

#check (_root_.NewtonSystem.UnitBall.orbit : ℝ → ℕ → ℝ)

#check (_root_.NewtonSystem.UnitBall.orbit_eq_iterate : ∀ (t0 : ℝ) (k : ℕ),
  NewtonSystem.UnitBall.orbit t0 k = (NewtonSystem.UnitBall.step^[k]) t0)

#check (_root_.NewtonSystem.UnitBall.step_eq_neg_cube : ∀ t : ℝ,
  NewtonSystem.UnitBall.step t = -(t ^ (3 : ℕ)))

#check (_root_.NewtonSystem.UnitBall.abs_step_eq_cube : ∀ t : ℝ,
  |NewtonSystem.UnitBall.step t| = |t| ^ (3 : ℕ))

#check (_root_.tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by decide) :
  Filter.Tendsto (fun k : ℕ ↦ (3 : ℕ) ^ k) Filter.atTop Filter.atTop)

#check (_root_.NewtonSystem.UnitBall.orbit_tendsto_zero_of_abs_lt_one : ∀ t0 : ℝ,
  |t0| < 1 → Filter.Tendsto (NewtonSystem.UnitBall.orbit t0) Filter.atTop (nhds 0))

#check (_root_.NewtonSystem.UnitBall.step_isPeriodicPt_of_abs_eq_one : ∀ t0 : ℝ,
  |t0| = 1 → Function.IsPeriodicPt NewtonSystem.UnitBall.step 2 t0)

#check (_root_.NewtonSystem.UnitBall.orbit_add_two_eq_of_abs_eq_one : ∀ t0 : ℝ,
  |t0| = 1 → ∀ k : ℕ, NewtonSystem.UnitBall.orbit t0 (k + 2) = NewtonSystem.UnitBall.orbit t0 k)

#check (_root_.NewtonSystem.UnitBall.abs_orbit_tendsto_atTop_of_one_lt_abs : ∀ t0 : ℝ,
  1 < |t0| → Filter.Tendsto (fun k ↦ |NewtonSystem.UnitBall.orbit t0 k|)
    Filter.atTop Filter.atTop)
