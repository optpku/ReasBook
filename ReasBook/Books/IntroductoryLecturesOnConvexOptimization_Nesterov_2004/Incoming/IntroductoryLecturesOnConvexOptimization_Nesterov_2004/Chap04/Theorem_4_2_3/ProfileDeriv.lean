/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileSpline
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivatives of the cap and of the one-variable coefficient functions
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {f : ℝ → ℝ} {x t r : ℝ}

theorem change_rate (hf : HasDerivAt f r x) (e : r = t) : HasDerivAt f t x := e ▸ hf

theorem wide_deriv (x : ℝ) : HasDerivAt wide (dw x) x := by
  apply change_rate (((p_deriv ((x-D)/W)).comp x
    (((hasDerivAt_id' x).sub_const D).div_const W)).const_mul (-μ))
  unfold dw
  ring

theorem dw_deriv (x : ℝ) : HasDerivAt dw (ddw x) x := by
  apply change_rate (((dp_deriv ((x-D)/W)).comp x
    (((hasDerivAt_id' x).sub_const D).div_const W)).const_mul (-μ/W))
  unfold ddw
  ring

theorem tiny_deriv (x : ℝ) : HasDerivAt tiny (dt x) x := by
  apply change_rate (((p_deriv (2*(x-D))).comp x
    (((hasDerivAt_id' x).sub_const D).const_mul 2)).const_mul (-1001*h^2))
  unfold dt
  ring

theorem dt_deriv (x : ℝ) : HasDerivAt dt (ddt x) x := by
  apply change_rate (((dp_deriv (2*(x-D))).comp x
    (((hasDerivAt_id' x).sub_const D).const_mul 2)).const_mul (-2002*h^2))
  unfold ddt
  ring

theorem q_deriv (x : ℝ) : HasDerivAt q (dq x) x := by
  have hi := (hasDerivAt_id' x).sub_const D
  have ha := (hat_deriv 1 (x-D)).comp x hi
  have hb := (hat_deriv 2 ((x-D)/W)).comp x (hi.div_const W)
  apply change_rate ((ha.add (hb.const_mul W)).const_mul (1e26*h^3))
  unfold dq
  have := Wpos
  field_simp

theorem dq_deriv (x : ℝ) : HasDerivAt dq (ddq x) x := by
  have hi := (hasDerivAt_id' x).sub_const D
  have ha := (dhat_deriv 1 (x-D) (by norm_num)).comp x hi
  have hb := (dhat_deriv 2 ((x-D)/W) (by norm_num)).comp x (hi.div_const W)
  apply change_rate ((ha.add hb).const_mul (1e26*h^3))
  unfold ddq
  ring

theorem smooth_deriv (y : ℝ) : HasDerivAt smooth (ds y) y := by
  apply change_rate (((((hasDerivAt_id' y).div_const a).cos).const_sub 1).const_mul (a^2))
  have := apos
  unfold ds
  field_simp

theorem ds_deriv (y : ℝ) : HasDerivAt ds (dds y) y := by
  apply change_rate ((((hasDerivAt_id' y).div_const a).sin).const_mul a)
  have := apos
  unfold dds
  field_simp

theorem oscillation_deriv (y : ℝ) : HasDerivAt oscillation (do₁ y) y := by
  apply change_rate ((((hasDerivAt_id' y).div_const b).sin).const_mul b)
  have := bpos
  unfold do₁
  field_simp

theorem do₁_deriv (y : ℝ) : HasDerivAt do₁ (do₂ y) y := by
  apply change_rate (((hasDerivAt_id' y).div_const b).cos)
  unfold do₂
  ring

theorem cap_deriv (y : ℝ) (hy : 0 < y) : HasDerivAt capValue (capGrad y*y) y := by
  have hp := Rpos
  apply glued (m:=R) (f₁:=fun s => R/3+s^2/R-s^3/(3*R^2)) (f₂:=fun s => s)
  · intro t ht
    rw [capValue,if_pos ht]
  · intro t ht
    rcases ht.eq_or_lt with ht|ht
    · subst t
      rw [capValue,if_pos le_rfl]
      field_simp
      ring
    rw [capValue,if_neg ht.not_ge]
  · intro ht
    rw [capGrad,if_pos ht]
    have hi := hasDerivAt_id' y
    apply change_rate ((((hi.pow 2).div_const R).const_add (R/3)).sub
      ((hi.pow 3).div_const (3*R^2)))
    norm_num
    ring
  intro ht
  apply change_rate (hasDerivAt_id' y)
  rw [capGrad]
  split_ifs with hu
  · rw [le_antisymm ht hu]
    field_simp
    ring
  field_simp

theorem capGrad_deriv (y : ℝ) (hy : 0 < y) :
    HasDerivAt capGrad (-capRank y*y) y := by
  have hp := Rpos
  apply glued (m:=R) (f₁:=fun s => 2/R-s/R^2) (f₂:=fun s => s⁻¹)
  · intro t ht; rw [capGrad,if_pos ht]
  · intro t ht
    rcases ht.eq_or_lt with ht|ht
    · subst t
      rw [capGrad,if_pos le_rfl]
      field_simp
      ring
    rw [capGrad,if_neg ht.not_ge,one_div]
  · intro ht
    rw [capRank,if_pos ht]
    apply change_rate (((hasDerivAt_id' y).div_const (R^2)).const_sub (2/R))
    field_simp
  intro ht
  apply change_rate ((hasDerivAt_id' y).inv hy.ne')
  rw [capRank]
  split_ifs with hu
  · rw [le_antisymm ht hu]
    field_simp
  field_simp

end Profile

end AcceleratedCubic.Excursion
