/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuning each sufficiently long trajectory by the intermediate value theorem
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

variable (n : ℕ)

theorem continuous_V (k : ℕ) : Continuous (fun r => (trial n r).V k) := by
  simp only [Trial.V,Trial.S,trial,slope]
  split <;> fun_prop

theorem continuous_X (k : ℕ) : Continuous (fun r => (trial n r).X k) := by
  induction k with
  | zero => simp only [Trial.X]; exact continuous_const
  | succ k ih =>
    have hv := continuous_V n k
    have hd : Continuous (fun r => (trial n r).d) := by
      simp only [Trial.d,trial,slope]
      fun_prop
    have he : Continuous (fun r => (trial n r).e) := by
      simp only [Trial.e,trial,slope]
      fun_prop
    simp only [Trial.X,tK,blend]
    split_ifs <;> fun_prop

theorem continuous_aim : Continuous (aim n) := by
  have hx := continuous_X n (K n)
  have hv := continuous_V n (K n)
  unfold aim Trial.center Trial.Y blend
  simp only [tK]
  fun_prop

theorem tune :
    ∀ᶠ n in atTop, ∃ r ∈ box, (trial n r).X (M n) = aim n r := by
  filter_upwards [undershoot,overshoot] with n hl hr
  obtain ⟨r,hu,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/4)
    ((continuous_X n (M n)).sub (continuous_aim n)).continuousOn
    (show 0 ∈ Set.Icc ((trial n 0).X (M n) - aim n 0)
      ((trial n (1/4)).X (M n) - aim n (1/4)) from
        ⟨sub_nonpos.mpr hl.le,sub_nonneg.mpr hr.le⟩)
  exact ⟨r,hu,sub_eq_zero.mp he⟩

def Matches (r : ℕ → ℝ) := ∀ᶠ n in atTop, (trial n (r n)).X (M n) = aim n (r n)

theorem matched : ∃ r : ℕ → ℝ, Family r ∧ Matches r := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 tune
  have h (n : ℕ) : ∃ r ∈ box, N ≤ n → (trial n r).X (M n) = aim n r := by
    by_cases hn : N ≤ n
    · obtain ⟨r,hr,he⟩ := hN n hn
      exact ⟨r,hr,fun _ => he⟩
    exact ⟨0,box_zero,fun hh => (hn hh).elim⟩
  choose r hr he using h
  exact ⟨r,hr,eventually_atTop.2 ⟨N,he⟩⟩

end History

end Profile

end AcceleratedCubic.Excursion
