/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The slope parameter and the two exact terminal momenta
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

def slope (n : ℕ) (r : ℝ) := (1-r)*drop*xi n
def trial (n : ℕ) (r : ℝ) : Trial :=
  ⟨K n,(drop-slope n r)/(3*J n^2),slope n r/(3*J n^2)⟩
def box := Set.Icc (0:ℝ) (1/4)

theorem box_zero : (0:ℝ) ∈ box := by norm_num [box]
theorem box_end : (1/4:ℝ) ∈ box := by norm_num [box]

variable (n : ℕ) {r : ℝ}

theorem slope_bounds (hr : r ∈ box) :
    0 < slope n r ∧ slope n r ≤ drop*xi n ∧ slope n r < drop := by
  have hx := (xi_bounds n).1
  have hh := (xi_bounds n).2.1.trans_lt (xi_bounds n).2.2
  have hd := drop_pos
  have h : 0 < 1-r := by linarith only [hr.2]
  unfold slope
  rw [mul_assoc]
  have hu := mul_le_of_le_one_left (mul_pos hd hx).le (sub_le_self 1 hr.1)
  exact ⟨by positivity,hu,hu.trans_lt (mul_lt_of_lt_one_right hd hh)⟩

theorem p_pos (hr : r ∈ box) : 0 < (trial n r).p :=
  div_pos (sub_pos.mpr (slope_bounds n hr).2.2) (by have := J_pos n; positivity)

theorem q_pos (hr : r ∈ box) : 0 < (trial n r).q :=
  div_pos (slope_bounds n hr).1 (by have := J_pos n; positivity)

theorem tK (r : ℝ) : (trial n r).K = K n := rfl

theorem sK (r : ℝ) : (trial n r).S (K n) = (1-(1-r)*xi n)*Q n := by
  rw [(trial n r).S_left (le_refl (K n))]
  unfold trial
  dsimp
  unfold Q slope
  ring

theorem sM (r : ℝ) : (trial n r).S (M n) = r*Q n := by
  have hs := sub_pos.mpr (M_mass n)
  rw [Trial.S_right (t:=trial n r) (K_M n).le]
  unfold trial
  dsimp
  unfold Q slope xi
  have := J_pos n
  field_simp
  ring

theorem sM_pos (hr : r ∈ box) : 0 ≤ (trial n r).S (M n) := by
  rw [sM]
  exact mul_nonneg hr.1 (div_pos (mul_pos drop_pos (sub_pos.mpr (K_mass n)))
    (by have := J_pos n; positivity)).le

theorem dJ (hr : r ∈ box) : J n * (trial n r).d = √(drop-slope n r) := by
  have hj := J_pos n
  have hh := (slope_bounds n hr).2.2
  change J n * √(3*((drop-slope n r)/(3*J n^2))) = _
  rw [show 3*((drop-slope n r)/(3*J n^2))=(drop-slope n r)/J n^2 by ring,
    Real.sqrt_div (sub_nonneg.mpr hh.le),Real.sqrt_sq hj.le,mul_div_cancel₀ _ hj.ne']

theorem eJ (hr : r ∈ box) : J n * (trial n r).e = √(slope n r) := by
  have hj := J_pos n
  change J n * √(3*(slope n r/(3*J n^2))) = _
  rw [show 3*(slope n r/(3*J n^2))=slope n r/J n^2 by ring,
    Real.sqrt_div (slope_bounds n hr).1.le,Real.sqrt_sq hj.le,mul_div_cancel₀ _ hj.ne']

theorem before (hr : r ∈ box) :
    2/3*(trial n r).V (K n) + (K n:ℝ)*(trial n r).d/4 -
      4/(K n:ℝ)*(trial n r).V (K n) ≤ (trial n r).X (K n) ∧
    (trial n r).X (K n) ≤ 2/3*(trial n r).V (K n) + ((K n:ℝ)+7)*(trial n r).d/4 :=
  (trial n r).before (p_pos n hr) (K_pos n)

def avg (n : ℕ) (r : ℝ) := Trial.mean ((trial n r).V (K n)) ((trial n r).V (M n))
def expected (n : ℕ) (r : ℝ) :=
  fraction n*(trial n r).X (K n)+(1-fraction n)*avg n r

theorem after (hr : r ∈ box) :
    expected n r - ((M n:ℝ)+3)*(trial n r).e/4 ≤ (trial n r).X (M n) ∧
    (trial n r).X (M n) ≤ expected n r + 3/(M n:ℝ)*(trial n r).V (K n) :=
  (trial n r).after (q_pos n hr) (K_pos n) (K_M n).le (sM_pos n hr)

end History

end Profile

end AcceleratedCubic.Excursion
