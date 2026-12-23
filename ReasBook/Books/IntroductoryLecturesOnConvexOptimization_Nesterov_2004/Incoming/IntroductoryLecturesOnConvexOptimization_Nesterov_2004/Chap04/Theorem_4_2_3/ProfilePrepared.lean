/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileSteps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Checking an entire history using only scalar endpoint tests
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient
open CubicComparison

structure Prepared (t : Trial) (J η : ℝ) (M : ℕ) : Prop where
  pos : 0 < J
  clock : (M:ℝ) = 3*J
  small : 0 ≤ η
  p : t.p = (drop-η)/(3*J^2)
  q : t.q = η/(3*J^2)
  hp : 0 ≤ t.p
  hq : 0 ≤ t.q
  first : 1 ≤ t.K
  last : t.K < M
  nonnegative : 0 ≤ t.S M
  lower : t.X 1 ≤ t.X t.K
  gap : 2*R + (gate+3) + J*t.e ≤ J*(t.center-t.X t.K)
  target : t.X M = t.center+(gate+3)/J

namespace Prepared

variable {t : Trial} {J η : ℝ} {M k : ℕ} (r : Prepared t J η M)

include r

theorem initial : 0 ≤ t.X t.K := by
  refine le_trans ?_ r.lower
  rw [t.X_one]
  exact mul_nonneg (Real.sqrt_nonneg _) t.d_pos

theorem center : 0 ≤ t.center := by
  have h : 0 ≤ J*(t.center-t.X t.K) := le_trans (by
    have := Rpos
    have := gate_pos
    have := r.pos
    have := t.e_pos
    positivity) r.gap
  exact r.initial.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right h r.pos))

theorem upper : t.X M ≤ t.X (t.K+1) := by
  rw [r.target,t.first_pair r.first]
  have hj := r.pos
  apply (mul_le_mul_iff_right₀ hj).mp
  rw [mul_add,mul_div_cancel₀ _ hj.ne']
  linarith only [r.gap,Rpos]

theorem left {u : ℝ} (hu : u ≤ t.X t.K) :
    LineData (scaled J t.center η) u (-3*t.p) := by
  rw [r.p]
  apply on_left r.pos
  linarith only [r.gap,mul_le_mul_of_nonneg_left hu r.pos.le,gate_pos,
    mul_nonneg r.pos.le t.e_pos]

theorem right {u : ℝ} (hu : t.X M ≤ u) :
    LineData (scaled J t.center η) u (3*t.q) := by
  rw [r.q]
  apply on_right r.pos
  rw [r.target] at hu
  have hh := mul_le_mul_of_nonneg_left hu r.pos.le
  rw [mul_add,mul_div_cancel₀ _ r.pos.ne'] at hh
  linarith only [hh]

theorem dual (hk : 1 ≤ k) (hi : k ≤ M) : 0 ≤ t.S k := by
  rcases le_total k t.K with h|h
  · exact t.S_pos r.hp hk h
  exact r.nonnegative.trans (t.falling r.hq h hi)

theorem equations (hk : 1 ≤ k) (hi : k < M) :
    let f := scaled J t.center η
    let y := t.Y k • axial
    let z := t.X (k+1) • axial
    force (hessian f y) 1 (y-z) = ∇ f y ∧
    t.S k • axial - (weight k/3) • ∇ f z = t.S (k+1) • axial := by
  dsimp only
  rcases lt_or_ge k t.K with hl|hl
  · have h := t.before_bound r.hp r.lower (k:=k+1) (by omega) hl
    have hy : t.Y k ≤ t.X t.K := by
      rw [t.X_left hk hl] at h
      linarith only [h,t.d_pos]
    constructor
    · rw [t.X_left hk hl]
      exact left_step (r.left hy) r.hp
    rw [(r.left h).gradient,t.S_rise hl,smul_smul,← sub_smul]
    congr 1
    ring
  have h := t.after_bound r.hq r.upper (k:=k+1) (by omega) hi
  have hy : t.X M ≤ t.Y k := by
    rw [t.X_right hk hl] at h
    linarith only [h,t.e_pos]
  constructor
  · rw [t.X_right hk hl]
    exact right_step (r.right hy) r.hq
  rw [(r.right h).gradient,t.S_fall hl,smul_smul,← sub_smul]
  congr 1
  ring

theorem agree {x s : ℕ → Plane} (o : Orbit (scaled J t.center η) x s)
    (hk : 1 ≤ k) (hi : k ≤ M) : x k = t.X k • axial ∧ s k = t.S k • axial := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨unique_step (scaled_unit r.pos) (scaled_convex r.pos) (by norm_num) o.first
      (first_step (r.left r.initial) r.hp),?_⟩
    rw [o.initial,t.S_left r.first,mass_one,sub_self,mul_zero,zero_smul]
  | succ k hk ih =>
    obtain ⟨hx,hs⟩ := ih (by omega)
    have hh := o.next k hk
    rw [hx,hs,scalar_mix _ _ (r.dual hk (by omega))] at hh
    obtain ⟨h₁,h₂⟩ := r.equations hk hi
    have he := unique_step (scaled_unit r.pos) (scaled_convex r.pos) zero_lt_one hh h₁
    refine ⟨he,?_⟩
    rw [o.update k hk,hs,he]
    exact h₂

theorem landing : ∃ l : Landing, l.J = J ∧ l.c = t.center ∧ l.η = η ∧
    l.U 0 = t.S M • axial := by
  obtain ⟨x,s,o⟩ := orbit_exists (scaled_unit (η:=η) (c:=t.center) r.pos) (scaled_convex r.pos)
  obtain ⟨hx,hs⟩ := r.agree o (r.first.trans r.last.le) le_rfl
  have hh : zoom J t.center (x M) = point start := by
    rw [hx,r.target,unzoom_axis r.pos]
    apply two
    · simp [start_real,gate]
    simp [start,launch]
  exact ⟨⟨M,J,t.center,η,x,s,r.pos,r.clock,r.center,r.small,o,hh⟩,rfl,rfl,rfl,hs⟩

end Prepared

end Profile

end AcceleratedCubic.Excursion
