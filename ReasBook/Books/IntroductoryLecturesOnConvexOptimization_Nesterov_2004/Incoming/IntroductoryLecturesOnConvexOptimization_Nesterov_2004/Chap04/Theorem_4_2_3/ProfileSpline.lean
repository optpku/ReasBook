/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileField
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating the compact perturbations at all joining points
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Set Filter Topology

theorem glued {f f₁ f₂ : ℝ → ℝ} {m x d : ℝ}
    (h₁ : ∀ t, t ≤ m → f t = f₁ t) (h₂ : ∀ t, m ≤ t → f t = f₂ t)
    (l : x ≤ m → HasDerivAt f₁ d x) (r : m ≤ x → HasDerivAt f₂ d x) :
    HasDerivAt f d x := by
  rcases lt_trichotomy x m with h|h|h
  · apply (l h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht using h₁ t (le_of_lt ht)
  · subst x
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a:=m)]
    exact ((l le_rfl).hasDerivWithinAt.congr (fun t ht => h₁ t ht) (h₁ m le_rfl)).union
      ((r le_rfl).hasDerivWithinAt.congr (fun t ht => h₂ t ht) (h₂ m le_rfl))
  apply (r h.le).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with t ht using h₂ t (le_of_lt ht)

theorem pos_square (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^2) (2*max x 0) x := by
  apply glued (m:=0) (f₁:=fun _ => 0) (f₂:=fun t => t^2)
  · intro t ht; simp [max_eq_right ht]
  · intro t ht; rw [max_eq_left ht]
  · intro h; simpa [max_eq_right h] using hasDerivAt_const x (0:ℝ)
  intro h
  rw [max_eq_left h]
  convert (hasDerivAt_id' x).pow 2 using 1 <;> try rfl
  norm_num

theorem pos_cube (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^3) (3*(max x 0)^2) x := by
  apply glued (m:=0) (f₁:=fun _ => 0) (f₂:=fun t => t^3)
  · intro t ht; simp [max_eq_right ht]
  · intro t ht; rw [max_eq_left ht]
  · intro h; simpa [max_eq_right h] using hasDerivAt_const x (0:ℝ)
  intro h
  rw [max_eq_left h]
  convert (hasDerivAt_id' x).pow 3 using 1 <;> try rfl
  norm_num

theorem cube_deriv (y : ℝ) :
    HasDerivAt (fun t : ℝ => 0.96/6*|t|^3) (0.48*|y| *y) y := by
  apply glued (m:=0) (f₁:=fun t => -0.16*t^3) (f₂:=fun t => 0.16*t^3)
  · intro t ht; rw [abs_of_nonpos ht]; ring
  · intro t ht; rw [abs_of_nonneg ht]; ring
  · intro h
    rw [abs_of_nonpos h]
    convert ((hasDerivAt_id' y).pow 3).const_mul (-0.16) using 1 <;> try rfl
    norm_num
    ring
  intro h
  rw [abs_of_nonneg h]
  convert ((hasDerivAt_id' y).pow 3).const_mul 0.16 using 1 <;> try rfl
  norm_num
  ring

theorem vertical_deriv (y : ℝ) :
    HasDerivAt (fun t : ℝ => 0.48*|t| *t) (0.96*|y|) y := by
  apply glued (m:=0) (f₁:=fun t => -0.48*t^2) (f₂:=fun t => 0.48*t^2)
  · intro t ht; rw [abs_of_nonpos ht]; ring
  · intro t ht; rw [abs_of_nonneg ht]; ring
  · intro h
    rw [abs_of_nonpos h]
    convert ((hasDerivAt_id' y).pow 2).const_mul (-0.48) using 1 <;> try rfl
    norm_num
    ring
  intro h
  rw [abs_of_nonneg h]
  convert ((hasDerivAt_id' y).pow 2).const_mul 0.48 using 1 <;> try rfl
  norm_num
  ring

theorem p_deriv (x : ℝ) : HasDerivAt p (dp x) x := by
  convert (pos_cube (1-x^2)).comp x (((hasDerivAt_id' x).pow 2).const_sub 1) using 1 <;> try rfl
  unfold dp
  norm_num
  ring

theorem dp_deriv (x : ℝ) : HasDerivAt dp (ddp x) x := by
  have hu := (pos_square (1-x^2)).comp x (((hasDerivAt_id' x).pow 2).const_sub 1)
  convert (((hasDerivAt_id' x).const_mul (-6)).mul hu) using 1 <;> try rfl
  unfold ddp
  norm_num
  ring

theorem hat_deriv (m x : ℝ) : HasDerivAt (hat m) (dhat m x) x := by
  have hi := hasDerivAt_id' x
  have hu (t : ℝ) := (pos_cube (t-x)).comp x (hi.const_sub t)
  have he := (pos_cube (-x)).comp x hi.neg
  convert (((hu m).sub (he.const_mul 2)).add (hu (-m))).div_const 6 using 1 <;> try rfl
  unfold dhat
  ring

theorem dhat_deriv (m x : ℝ) (hm : 0 < m) : HasDerivAt (dhat m) (ddhat m x) x := by
  have hi := hasDerivAt_id' x
  have hu (t : ℝ) := (pos_square (t-x)).comp x (hi.const_sub t)
  have he := (pos_square (-x)).comp x hi.neg
  convert (((hu m).sub (he.const_mul 2)).add (hu (-m))).neg.div_const 2 using 1 <;> try rfl
  unfold ddhat
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,max_eq_left (show 0 ≤ m-x by linarith),
      max_eq_left (show 0 ≤ -x by linarith)]
    rcases le_total x (-m) with hx|hx
    · rw [max_eq_right (show m- -x ≤ 0 by linarith),max_eq_left (show 0 ≤ -m-x by linarith)]
      ring
    rw [max_eq_left (show 0 ≤ m- -x by linarith),max_eq_right (show -m-x ≤ 0 by linarith)]
    ring
  rw [abs_of_nonneg h,max_eq_right (show -x ≤ 0 by linarith),
    max_eq_right (show -m-x ≤ 0 by linarith)]
  ring

end Profile

end AcceleratedCubic.Excursion
