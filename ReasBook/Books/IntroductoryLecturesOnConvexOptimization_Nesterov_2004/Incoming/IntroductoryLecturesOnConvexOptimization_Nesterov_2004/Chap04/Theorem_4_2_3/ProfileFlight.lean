/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfilePulse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite excursion for the explicit planar profile
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {x y : ℝ}

theorem terminal (hx : edge-2 ≤ x) (hu : x ≤ edge)
    (hy : |y| ≤ 0.000572*base x) : 0.499*base x*y^2 ≤ F x y := by
  have hp := pos_x hx
  have hx' : W ≤ |x-D| := by
    linarith only [hu,neg_le_abs (x-D),size.half,far,Wpos]
  have hh := tiny_zero (show 0.5 ≤ |x-D| by linarith only [hx',long])
  rw [F,(wide_zero hx').1,hh.1,zero_mul,zero_mul,add_zero,add_zero,capValue,
    if_neg (outer hx y).1.not_ge]
  have ht : radius x y ≤ 1.001*x := by
    have hi := rad_top x y
    rw [abs_of_pos hp] at hi
    linarith only [hi,hx,hy,base_le hx,edge_wide]
  have he : 0.499*base x*y^2 ≤ 1e20*(radius x y-x) := by
    have hb := (outer hx y).2
    unfold base
    field_simp
    linarith only [rsq x y,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hb),
      mul_nonneg hp.le (sub_nonneg.mpr hb)]
  linarith only [he,q_nonneg x,pow_nonneg (abs_nonneg y) 3]

/-- Starting abscissa for the limiting equations. -/
def count : ℕ := 2*10^450+2
def start : State := launch D count

theorem count_real : (count:ℝ) = 2*W+2 := by norm_num [count,W]

theorem start_real : start.X = D+2*W+3 := by
  rw [start,launch]
  dsimp only
  rw [count_real]
  ring

/-- For this particular profile, every trajectory of the scaled
equations leaves the region where a constant of fourteen could hold. -/
theorem exceeds {s : ℕ → State} (hs : s 0 = start)
    (hj : ∀ i, ∃ u, Move field (s i) (s (i+1)) u) :
    ∃ i, 14 < 27*F (s i).X (s i).Y := by
  have ht : (count:ℝ) ≤ 1e451 := by rw [count_real]; norm_num [W]
  obtain ⟨i,hi⟩ := scaled_excursion approach strip pulse ht hs hj (F:=F)
    (fun _ _ => terminal)
  exact ⟨i,by linarith⟩

end Profile

end AcceleratedCubic.Excursion
