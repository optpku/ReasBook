/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionScheme
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scalar interpolation experiment with two constant gradients
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open Real

def mass (k : ℕ) : ℝ := (k:ℝ)*(k+1)*(k+2)/6

def total (k : ℕ) : ℝ := mass k*((k:ℝ)+3)/4

@[simp] theorem mass_one : mass 1 = 1 := by norm_num [mass]

@[simp] theorem total_one : total 1 = 1 := by norm_num [total]

theorem mass_step (k : ℕ) : mass (k+1) = mass k + weight k := by
  unfold mass weight
  push_cast
  ring

theorem total_step (k : ℕ) : total (k+1) = total k + mass (k+1) := by
  unfold total mass
  push_cast
  ring

theorem mass_weight (k : ℕ) : 3*mass k = (k:ℝ)*weight k := by
  unfold mass weight
  ring

theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

theorem weight_incr (k : ℕ) : weight k ≤ weight (k+1) := by
  unfold weight
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem mass_mono : StrictMono mass := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [mass_step]
  exact lt_add_of_pos_right _ (weight_pos i)

theorem mass_ge {k : ℕ} (hk : 1 ≤ k) : (k:ℝ) ≤ mass k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hi : 1 ≤ weight k :=
      (show (1:ℝ) ≤ weight 0 by norm_num [weight]).trans
        (monotone_nat_of_le_succ weight_incr (Nat.zero_le k))
    rw [Nat.cast_succ,mass_step]
    exact add_le_add ih hi

theorem mass_pos {k : ℕ} (hk : 1 ≤ k) : 0 < mass k :=
  lt_of_lt_of_le (by exact_mod_cast hk : (0:ℝ) < k) (mass_ge hk)

def blend (k : ℕ) (x v : ℝ) := ((k:ℝ)*x+3*v)/(k+3)

theorem blend_mass (k : ℕ) (x v : ℝ) :
    mass (k+1)*blend k x v = mass k*x + weight k*v := by
  unfold blend mass weight
  push_cast
  rw [show (k:ℝ)+1+2=k+3 by ring]
  field_simp
  ring

theorem blend_gap (k : ℕ) (x v : ℝ) :
    blend k x v-x = 3*(v-x)/((k:ℝ)+3) := by
  unfold blend
  field_simp
  ring

structure Trial where
  K : ℕ
  p : ℝ
  q : ℝ

namespace Trial

variable (t : Trial)

/-- The momentum and its inverse radial image. -/
def S (k : ℕ) :=
  if k ≤ t.K then t.p*(mass k-1)
  else t.p*(mass t.K-1)-t.q*(mass k-mass t.K)

def V (k : ℕ) := √(t.S k)
def d := √(3*t.p)
def e := √(3*t.q)

def X : ℕ → ℝ
  | 0 => 0
  | k+1 => if k = 0 then √2 * t.d else
      blend k (X k) (t.V k) + if k < t.K then t.d else -t.e

def Y (k : ℕ) := blend k (t.X k) (t.V k)
def center := (t.X t.K+t.Y t.K)/2

variable {k : ℕ}

@[simp] theorem X_one : t.X 1 = √2 * t.d := by rw [X,if_pos rfl]

theorem X_left (hk : 1 ≤ k) (hi : k < t.K) : t.X (k+1) = t.Y k+t.d := by
  rw [X,if_neg (by omega),if_pos hi]
  rfl

theorem X_right (hk : 1 ≤ k) (hi : t.K ≤ k) : t.X (k+1) = t.Y k-t.e := by
  rw [X,if_neg (by omega),if_neg hi.not_gt]
  rfl

theorem S_left (hi : k ≤ t.K) : t.S k = t.p*(mass k-1) := if_pos hi

theorem S_right (hi : t.K ≤ k) :
    t.S k = t.p*(mass t.K-1)-t.q*(mass k-mass t.K) := by
  rcases hi.eq_or_lt with h|h
  · subst k
    simp [S]
  exact if_neg h.not_ge

theorem S_rise (hi : k < t.K) : t.S (k+1) = t.S k+t.p*weight k := by
  rw [t.S_left hi,t.S_left hi.le,mass_step]
  ring

theorem S_fall (hi : t.K ≤ k) : t.S (k+1) = t.S k-t.q*weight k := by
  rw [t.S_right (by omega : t.K≤k+1),t.S_right hi,mass_step]
  ring

theorem rising (hp : 0 ≤ t.p) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t.K) :
    t.S i ≤ t.S j := by
  rw [t.S_left (hij.trans hj),t.S_left hj]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (mass_mono.monotone hij) le_rfl) hp

theorem falling (hq : 0 ≤ t.q) {i j : ℕ} (hi : t.K ≤ i) (hij : i ≤ j) :
    t.S j ≤ t.S i := by
  rw [t.S_right hi,t.S_right (hi.trans hij)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub (mass_mono.monotone hij) le_rfl) hq) _

theorem S_pos (hp : 0 ≤ t.p) (hk : 1 ≤ k) (hi : k ≤ t.K) : 0 ≤ t.S k := by
  have h := t.rising hp hk hi
  rwa [t.S_left (hk.trans hi),mass_one,sub_self,mul_zero] at h

theorem square (hs : 0 ≤ t.S k) : t.V k^2 = t.S k := Real.sq_sqrt hs
theorem V_pos (k : ℕ) : 0 ≤ t.V k := Real.sqrt_nonneg _
theorem d_pos : 0 ≤ t.d := Real.sqrt_nonneg _
theorem e_pos : 0 ≤ t.e := Real.sqrt_nonneg _

theorem half_gap : t.center-t.X t.K = 3*(t.V t.K-t.X t.K)/(2*((t.K:ℝ)+3)) := by
  dsimp only [center,Y]
  rw [show ∀ x y : ℝ, (x+y)/2-x=(y-x)/2 by intros; ring,blend_gap]
  field_simp

end Trial

end AcceleratedCubic.Excursion
