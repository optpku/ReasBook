/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionSlice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding longitudinal motion by the change in transverse curvature
-/

noncomputable section

namespace AcceleratedCubic.Excursion

/-- Reference curvature away from the perturbations. -/
def base (x : ℝ) : ℝ := 1e20/x

/-- One step of length at most 2 is short compared with all the
horizontal positions used before reaching the terminal section. -/
def edge : ℝ := 1e20/196

theorem edge_wide : 1e17 + 2 ≤ edge := by norm_num [edge]

variable {x y : ℝ}

theorem base_pos (hx : 0 < x) : 0 < base x := by unfold base; positivity

theorem base_le (hx : edge - 2 ≤ x) : base x ≤ 197 := by
  have hp : 0 < x := by linarith only [hx,edge_wide]
  unfold base
  apply (div_le_iff₀ hp).mpr
  unfold edge at hx
  linarith only [hx]

theorem base_mono (hy : 0 < y) (h : y ≤ x) : base x ≤ base y :=
  div_le_div_of_nonneg_left (by norm_num) hy h

theorem base_close (hy : edge - 2 ≤ y) (hx : 0 < x) (h : x-y ≤ 2) :
    base y ≤ 1.000000000001*base x := by
  have hp : 0 < y := by linarith only [hy,edge_wide]
  unfold base
  field_simp
  linarith only [h,hy,edge_wide]

/-- Paying for the cumulative change of horizontal momentum by the
increase in the cube of the curvature. -/
theorem cubic_payment (hx : edge ≤ x) (h : 0.67 ≤ x-y) (h' : x-y ≤ 1.34) :
    2.46e-7*(base y)^4/1e20 ≤ 1.28e-7*((base y)^3-(base x)^3) := by
  have hp : 0 < x := by linarith only [hx,edge_wide]
  have hq : 0 < y := by linarith only [hx,h',edge_wide]
  have hu := base_pos hp
  have hv := base_pos hq
  have he := base_mono hq (show y ≤ x by linarith only [h])
  have hi := base_close (show edge - 2 ≤ y by linarith only [hx,h']) hp
    (show x-y ≤ 2 by linarith only [h'])
  have hg : 0.67*(base x)^2 ≤ 1e20*(base y-base x) := by
    have hs : (x-y)*base y*base x = 1e20*(base y-base x) := by
      unfold base
      field_simp
    rw [← hs,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h he hu.le (by linarith only [h])) hu.le
  have ha : 3*(base x)^2*(base y-base x) ≤ (base y)^3-(base x)^3 := by
    linarith only [mul_nonneg (sq_nonneg (base y-base x)) (show 0 ≤ base y+2*base x by positivity)]
  linarith only [ha,mul_le_mul_of_nonneg_right hg (sq_nonneg (base x)),
    pow_le_pow_left₀ hv.le hi 4,pow_pos hu 4]

variable {p q : State} {c : ℝ → ℝ} {v ε E χ : ℝ}

theorem Band.y_formula (s : Band p χ ε v E) :
    |p.Y| = E*(v/χ)^2*χ := by
  have he := s.interval.1
  have hv := s.pos
  have hc := s.stiffness
  have hn : 0 ≤ E := by linarith
  rw [s.position,abs_mul,abs_mul,abs_neg,abs_sign s.sign,abs_of_nonneg (show 0 ≤ E*(v/χ)
    by positivity),abs_of_pos hv,one_mul]
  field_simp

theorem Band.y_top (s : Band p χ ε v E) (hb : χ ≤ base p.X) :
    |p.Y| ≤ 0.000572*base p.X := by
  have hc := s.stiffness
  rw [s.y_formula]
  have hi := pow_le_pow_left₀ (div_pos s.pos hc).le s.rel 2
  have hj := mul_le_mul s.interval.2 hi (sq_nonneg (v/χ)) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hj hc.le,hb,hc]

theorem Band.y_bottom (s : Band p χ ε v E) (h : 0.018 ≤ v/χ) :
    0.0003888*χ ≤ |p.Y| := by
  have hc := s.stiffness
  rw [s.y_formula]
  have hi := pow_le_pow_left₀ (by norm_num) h 2
  have hj := mul_le_mul s.interval.1 hi (by norm_num) (by linarith only [s.interval.1])
  linarith only [mul_le_mul_of_nonneg_right hj hc.le]

theorem Band.final (s : Band p (base p.X) ε v E)
    (hx : p.X ≤ edge) (hp : 0 < p.X) (h : 0.018 ≤ v/base p.X) {F : ℝ}
    (hf : 0.499*base p.X*p.Y^2 ≤ F) : 0.56 < F := by
  have hb : 196 ≤ base p.X := by
    unfold base
    apply (le_div_iff₀ hp).mpr
    unfold edge at hx
    linarith only [hx]
  have hu := pow_le_pow_left₀ (show 0 ≤ 0.0003888*base p.X by linarith) (s.y_bottom h) 2
  rw [sq_abs] at hu
  linarith only [mul_le_mul_of_nonneg_left hu s.stiffness.le,
    pow_le_pow_left₀ (by norm_num) hb 3,hf]

/-- A bound in terms of position rather than elapsed iteration count. -/
def Budget (D h : ℝ) (p : State) : Prop :=
  |p.U| ≤ 2e28*h^3*(2*D-p.X)+1.28e-7*(base p.X)^3

theorem Budget.next {D h : ℝ}
    (hb : Budget D h p) (hh : 0 < h) (hp : edge ≤ p.X)
    (hd : 0.67 ≤ p.X-q.X ∧ p.X-q.X ≤ 1.34)
    (hy : |q.Y| ≤ 0.000572*base q.X)
    (hu : |q.U-p.U| ≤ 1e28*h^3+0.75*(base q.X)^2*q.Y^2/1e20) :
    Budget D h q := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hi
  have hj := mul_le_mul_of_nonneg_right hi (sq_nonneg (base q.X))
  have hm := abs_sub_abs_le_abs_sub q.U p.U
  unfold Budget at hb ⊢
  linarith only [hm,hu,hj,cubic_payment hp hd.1 hd.2,hb,
    mul_le_mul_of_nonneg_right hd.1 (pow_pos hh 3).le,pow_pos hh 3,
    pow_nonneg (base_pos (show 0 < q.X by linarith only [edge_wide,hp,hd.2])).le 4]

end AcceleratedCubic.Excursion
