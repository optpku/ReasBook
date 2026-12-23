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
# Error bounds for the two weighted sums, by telescoping adjacent cubes
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open Real

theorem endpoint_sums {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b^2-a^2)*a ≤ 2/3*(b^3-a^3) ∧ 2/3*(b^3-a^3) ≤ (b^2-a^2)*b := by
  have hb := ha.trans hab
  constructor
  · linarith only [mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ 2*b+a by positivity)]
  linarith only [mul_nonneg (sq_nonneg (b-a)) (show 0 ≤ b+2*a by positivity)]

namespace Trial

variable (t : Trial) {k : ℕ}

def leftError (k : ℕ) :=
  2/3*t.V k^3 - t.p*(mass k*t.X k - (total k-1+√2)*t.d)

def rightError (k : ℕ) :=
  t.q*(mass k*t.X k-mass t.K*t.X t.K + (total k-total t.K)*t.e)
    - 2/3*(t.V t.K^3-t.V k^3)

theorem left_step (hk : 1 ≤ k) (hi : k < t.K) :
    t.leftError (k+1)-t.leftError k =
      2/3*(t.V (k+1)^3-t.V k^3)-t.p*weight k*t.V k := by
  rw [leftError,leftError,t.X_left hk hi,Y,mul_add,blend_mass,total_step]
  ring

theorem right_step (hk : 1 ≤ k) (hi : t.K ≤ k) :
    t.rightError (k+1)-t.rightError k =
      t.q*weight k*t.V k-2/3*(t.V k^3-t.V (k+1)^3) := by
  rw [rightError,rightError,t.X_right hk hi,Y,mul_sub,blend_mass,total_step]
  ring

theorem left_bounds (hp : 0 ≤ t.p) (hk : 1 ≤ k) (hi : k ≤ t.K) :
    0 ≤ t.leftError k ∧ t.leftError k ≤ t.p*weight k*t.V k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [leftError,V,t.S_left hi]
  | succ k hk ih =>
    have he := t.left_step hk hi
    have hv : t.V k ≤ t.V (k+1) :=
      Real.sqrt_le_sqrt (t.rising hp (Nat.le_succ k) hi)
    have hc := endpoint_sums (t.V_pos k) hv
    have hj : t.V (k+1)^2-t.V k^2 = t.p*weight k := by
      have hj : k ≤ t.K := by omega
      rw [t.square (t.S_pos hp (by omega) hi),t.square (t.S_pos hp hk hj),t.S_rise hi]
      ring
    rw [hj] at hc
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_incr k) hp)
      (t.V_pos (k+1))
    obtain ⟨hl,hr⟩ := ih (by omega)
    constructor
    · linarith only [hl,he,hc.1]
    linarith only [hr,he,hc.2,hu]

theorem right_bounds (hq : 0 ≤ t.q) (ht : 1 ≤ t.K) (hi : t.K ≤ k)
    (hs : 0 ≤ t.S k) :
    0 ≤ t.rightError k ∧ t.rightError k ≤ t.q*weight k*(t.V t.K-t.V k) := by
  induction k, hi using Nat.le_induction with
  | base =>
    simp [rightError]
  | succ k hi ih =>
    have he := t.right_step (ht.trans hi) hi
    have h₁ := t.falling hq hi (Nat.le_succ k)
    have hv : t.V (k+1) ≤ t.V k := Real.sqrt_le_sqrt h₁
    have h₂ : t.V (k+1) ≤ t.V t.K :=
      Real.sqrt_le_sqrt (t.falling hq le_rfl (by omega))
    have hc := endpoint_sums (t.V_pos (k+1)) hv
    have hj : t.V k^2-t.V (k+1)^2 = t.q*weight k := by
      rw [t.square (hs.trans h₁),t.square hs,t.S_fall hi]
      ring
    rw [hj] at hc
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_incr k) hq)
      (sub_nonneg.mpr h₂)
    obtain ⟨hl,hr⟩ := ih (hs.trans h₁)
    constructor
    · linarith only [hl,he,hc.2]
    linarith only [hr,he,hc.1,hu]

end Trial

end AcceleratedCubic.Excursion
