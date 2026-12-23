/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Block

/-! # Coordinate estimates for the distances to the minimizer -/

noncomputable section

namespace TwoStepRestart

theorem coord_le (x : V) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem bump_le (x : V) : |bump (sumCoord x)| ≤ ‖x‖/50 := by
  have hs : |sumCoord x| ≤ 2*‖x‖ :=
    (abs_add_le (x 0) (x 1)).trans (by linarith only [coord_le x 0, coord_le x 1])
  have he : bump (sumCoord x) = slope (sumCoord x) 0 * sumCoord x := by
    simpa [show bump 0 = 0 by norm_num [bump]] using secant (sumCoord x) 0
  rw [he, abs_mul]
  exact (mul_le_mul (slope_le _ _) hs (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem distance {x : V} {d : ℝ} (h₀ : |G x 0| ≤ d) (h₁ : |G x 1| ≤ d) : ‖x‖ ≤ 3*d := by
  rw [G₀, abs_le] at h₀
  rw [G₁, abs_le] at h₁
  have ha := abs_le.mp (bump_le x)
  have hx : |x 0| ≤ d+‖x‖/50 := by rw [abs_le]; constructor <;> linarith
  have hy : |x 1| ≤ d+‖x‖/50 := by rw [abs_le]; constructor <;> linarith
  have hn : ‖x‖ ≤ |x 0|+|x 1| := by
    have hs : ‖x‖^2 ≤ (|x 0|+|x 1|)^2 := by
      rw [norm_sq, add_sq, sq_abs, sq_abs]
      linarith only [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
    exact le_of_sq_le_sq hs (by positivity)
  linarith [norm_nonneg x]

theorem State.lower (A : State) : A.p ≤ 3*‖A.x‖ := by
  have hx := A.gx
  rw [G₀] at hx
  linarith only [hx, (abs_le.mp (coord_le A.x 0)).2, (abs_le.mp (bump_le A.x)).2,
    norm_nonneg A.x]

theorem State.upper (A : State) : ‖A.x‖ ≤ 3*A.p := by
  have hp := A.ok.pos
  have ht := A.ok.tpos
  apply distance
  · rw [A.gx, abs_of_pos hp]
  · rw [A.gy, abs_of_pos (mul_pos hp ht)]
    exact mul_le_of_le_one_right hp.le (by linarith [A.ok.upper])

theorem Middle.lower {A : State} (m : Middle A) : A.p*m.s ≤ 3*‖m.y‖ := by
  have hx := m.gy
  rw [G₁] at hx
  linarith only [hx, (abs_le.mp (coord_le m.y 1)).2, (abs_le.mp (bump_le m.y)).2,
    norm_nonneg m.y]

theorem Middle.upper {A : State} (m : Middle A) : ‖m.y‖ ≤ 3*(A.p*A.t) := by
  have hp := A.ok.pos
  have ht := A.ok.tpos
  have hs := m.info.spos
  apply distance
  · rw [m.gx, neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity), mul_comm A.t A.p]
    exact mul_le_of_le_one_right (by positivity) (by linarith [m.info.sle, A.ok.upper])
  · rw [m.gy, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left m.info.sle hp.le

theorem even_estimate (A : State) :
    ‖(block A).next.x‖ ≤ 27*A.t*‖A.x‖^2 := by
  have hp := A.ok.pos
  have ht := A.ok.tpos
  have hs : A.p^2 ≤ (3*‖A.x‖)^2 := by gcongr; exact A.lower
  linarith only [(block A).next.upper, (block A).hi, mul_le_mul_of_nonneg_right hs ht.le]

theorem odd_estimate (A : State) :
    1/100000000*‖(block A).mid.y‖^2 < ‖(block (block A).next).mid.y‖ := by
  let B := (block A).next
  let m := (block B).mid
  have hp := A.ok.pos
  have ht := A.ok.tpos
  have hs : 2/15*A.t ≤ m.s := by
    have hh : A.t/3 ≤ B.t := by dsimp [B]; rw [(block A).rat]; exact (block A).mid.info.vlo
    linarith only [hh, m.info.slo]
  have hlow : A.p^2*A.t/100000 * (2/15*A.t) ≤ B.p*m.s :=
    mul_le_mul (block A).lo hs (by positivity) B.ok.pos.le
  have hup : ‖(block A).mid.y‖^2 ≤ (3*(A.p*A.t))^2 := by
    gcongr
    exact (block A).mid.upper
  change _ < ‖m.y‖
  linarith only [hup, hlow, m.lower, pow_pos (mul_pos hp ht) 2]

end TwoStepRestart
