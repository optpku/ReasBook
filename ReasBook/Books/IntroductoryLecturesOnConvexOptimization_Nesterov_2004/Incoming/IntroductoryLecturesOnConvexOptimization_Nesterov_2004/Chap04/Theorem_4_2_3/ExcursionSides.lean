/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionTrial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of all intermediate points by the two endpoints
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open Real

theorem endpoint_bound {x f : ℕ → ℝ} {a b i : ℕ} {c : ℝ}
    (ha : x a ≤ c) (hb : x b ≤ c)
    (hstep : ∀ k, a ≤ k → k < b → x (k+1) = blend k (x k) (f k))
    (hmono : ∀ k, a ≤ k → k < b → f k ≤ f (k+1))
    (hl : a ≤ i) (hr : i ≤ b) : x i ≤ c := by
  have rise (k : ℕ) (h : a ≤ k) (u : k ≤ b) (he : c < x k) : c < f k := by
    induction k, h using Nat.le_induction with
    | base => exact False.elim (he.not_ge ha)
    | succ k h ih =>
      apply lt_of_lt_of_le _ (hmono k h u)
      by_cases hc : c < x k
      · exact ih (by omega) hc
      rw [hstep k h u,blend,lt_div_iff₀ (by positivity)] at he
      linarith only [he,mul_le_mul_of_nonneg_left (le_of_not_gt hc) (Nat.cast_nonneg (α:=ℝ) k)]
  by_contra! hn
  suffices c < x b from this.not_ge hb
  have go (j : ℕ) (h : i ≤ j) (u : j ≤ b) : c < x j := by
    induction j, h using Nat.le_induction with
    | base => exact hn
    | succ j h ih =>
      have hj := ih (by omega)
      have hf := rise j (hl.trans h) (by omega) hj
      rw [hstep j (hl.trans h) u,blend,lt_div_iff₀ (by positivity)]
      linarith only [hf,mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg (α:=ℝ) j)]
  exact go b hr le_rfl

namespace Trial

variable (t : Trial) {k M : ℕ}

theorem before_bound (hp : 0 ≤ t.p) (ha : t.X 1 ≤ t.X t.K) (hk : 1 ≤ k) (hi : k ≤ t.K) :
    t.X k ≤ t.X t.K := by
  let f := fun j => t.V j+((j:ℝ)+3)*t.d/3
  refine endpoint_bound (f:=f) ha le_rfl ?_ ?_ hk hi
  · intro i hl hr
    rw [t.X_left hl hr,Y,blend,blend]
    dsimp only [f]
    field_simp
    ring
  intro i _ hr
  have h : t.V i ≤ t.V (i+1) :=
    Real.sqrt_le_sqrt (t.rising hp (Nat.le_succ _) hr)
  dsimp only [f]
  rw [Nat.cast_succ]
  linarith only [h,t.d_pos]

theorem after_bound (hq : 0 ≤ t.q) (ha : t.X M ≤ t.X (t.K+1))
    (hk : t.K < k) (hi : k ≤ M) : t.X M ≤ t.X k := by
  let f := fun j => -t.V j+((j:ℝ)+3)*t.e/3
  have hn : -t.X (t.K+1) ≤ -t.X M := neg_le_neg ha
  apply neg_le_neg_iff.mp
  refine endpoint_bound (x:=fun i => -t.X i) (f:=f) hn le_rfl ?_ ?_ hk hi
  · intro i hl _
    rw [t.X_right (by omega) (by omega),Y,blend,blend]
    dsimp only [f]
    field_simp
    ring
  intro i hl _
  have h : t.V (i+1) ≤ t.V i :=
    Real.sqrt_le_sqrt (t.falling hq (by omega) (Nat.le_succ _))
  dsimp only [f]
  rw [Nat.cast_succ]
  linarith only [h,t.e_pos]

theorem first_pair (ht : 1 ≤ t.K) :
    t.X (t.K+1) = t.center + (t.center-t.X t.K)-t.e := by
  rw [t.X_right ht le_rfl,center]
  ring

end Trial

end AcceleratedCubic.Excursion
