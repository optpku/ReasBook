/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An escaping solution of the exact line search, scalar recurrence -/

noncomputable section

open Filter Real

namespace VariableEliminationMethod.Escape

/-
Points on the two curves y = ±b(x) alternate. At the next point the slope of
the search line must be ±m(x), for the directional derivative to vanish.
The step solving the intersection condition is on the order of exp(-2x).
-/

def a (x : ℝ) := exp (-x)
def b (x : ℝ) := a x ^ 3
def m (x : ℝ) := (a x - 3 * b x) / 2

lemma a_pos (x : ℝ) : 0 < a x := exp_pos _

lemma b_pos (x : ℝ) : 0 < b x := pow_pos (a_pos x) _

lemma b_inv (x : ℝ) : b x * exp (3 * x) = 1 := by
  unfold b a
  rw [← exp_nat_mul, ← exp_add]
  norm_num

lemma a_anti : Antitone a := fun _ _ h => exp_le_exp.mpr (neg_le_neg h)

lemma a_le {x : ℝ} (hx : 15 ≤ x) : a x ≤ 1 / 16 := by
  unfold a
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp x])

lemma m_bounds {x : ℝ} (hx : 15 ≤ x) : a x / 4 ≤ m x ∧ m x ≤ a x / 2 := by
  have ht : a x ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (a_pos _).le (a_le hx) 2
  unfold m b
  constructor <;> nlinarith only [a_pos x, pow_pos (a_pos x) 3,
    mul_le_mul_of_nonneg_left ht (a_pos x).le]

lemma m_pos {x : ℝ} (hx : 15 ≤ x) : 0 < m x :=
  lt_of_lt_of_le (div_pos (a_pos x) (by norm_num)) (m_bounds hx).1

lemma m_near {x t : ℝ} (hx : 15 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1 / 6) :
    a x / 5 ≤ m (x + t) := by
  apply le_trans _ (m_bounds (x := x + t) (by linarith)).1
  have he : 4 / 5 ≤ exp (-t) := by linarith [add_one_le_exp (-t)]
  rw [show a (x + t) = a x * exp (-t) by rw [a, a, neg_add, exp_add]]
  linarith [mul_le_mul_of_nonneg_left he (a_pos x).le]

def Hits (x t : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) (1 / 6) ∧ t * m (x + t) = b x + b (x + t)

theorem exists_step {x : ℝ} (hx : 15 ≤ x) : ∃ t, Hits x t := by
  let g (t : ℝ) := t * m (x + t) - (b x + b (x + t))
  have hcont : Continuous g := by unfold g m b a; fun_prop
  have h0 : g 0 ≤ 0 := by simp only [g, zero_mul, add_zero]; linarith [b_pos x]
  have h1 : 0 ≤ g (1 / 6) := by
    have hb : b (x + 1 / 6) ≤ b x :=
      pow_le_pow_left₀ (a_pos _).le (a_anti (by linarith)) 3
    have h : 2 * b x ≤ a x / 30 := by
      have ht := pow_le_pow_left₀ (a_pos _).le (a_le hx) 2
      unfold b
      nlinarith only [a_pos x, mul_le_mul_of_nonneg_left ht (a_pos x).le]
    unfold g
    linarith [m_near hx (t := 1 / 6) (by norm_num) le_rfl]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1 / 6)
    hcont.continuousOn (show 0 ∈ Set.Icc (g 0) (g (1 / 6)) from ⟨h0, h1⟩)
  exact ⟨t, ht, sub_eq_zero.mp he⟩

lemma Hits.bounds {x t : ℝ} (h : Hits x t) (hx : 15 ≤ x) :
    a x ^ 2 ≤ t ∧ t ≤ 10 * a x ^ 2 := by
  obtain ⟨⟨ht, ht'⟩, he⟩ := h
  have hle := a_anti (le_add_of_nonneg_right (a := x) ht)
  have hu : m (x + t) ≤ a x :=
    (m_bounds (x := x + t) (by linarith)).2.trans (by linarith [a_pos (x+t)])
  have hb : b (x + t) ≤ b x := pow_le_pow_left₀ (a_pos _).le hle 3
  have h1 := mul_le_mul_of_nonneg_left hu ht
  have h2 := mul_le_mul_of_nonneg_left (m_near hx ht ht') ht
  have hp := b_pos (x+t)
  unfold b at hb he hp
  constructor <;> apply (mul_le_mul_iff_right₀ (a_pos x)).mp <;>
    nlinarith only [he, h1, h2, hb, hp]

def step (x : ℝ) : ℝ := if hx : 15 ≤ x then (exists_step hx).choose else 0

def X : ℕ → ℝ
  | 0 => 15
  | k+1 => X k + step (X k)

lemma X_ge (k : ℕ) : 15 ≤ X k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [X, step, dif_pos ih]
    exact ih.trans (le_add_of_nonneg_right (exists_step ih).choose_spec.1.1)

lemma step_spec (k : ℕ) : Hits (X k) (step (X k)) := by
  rw [step, dif_pos (X_ge k)]
  exact (exists_step (X_ge k)).choose_spec

lemma step_pos (k : ℕ) : 0 < step (X k) :=
  lt_of_lt_of_le (pow_pos (a_pos _) _) ((step_spec k).bounds (X_ge k)).1

theorem X_tendsto : Tendsto X atTop atTop := by
  have hm : Monotone X := monotone_nat_of_le_succ fun k => by
    rw [X]
    exact le_add_of_nonneg_right (step_pos k).le
  apply hm.tendsto_atTop_atTop
  intro y
  by_contra! h
  have hl (k : ℕ) : (k : ℝ) * a y ^ 2 ≤ X k := by
    induction k with
    | zero => norm_num [X]
    | succ k ih =>
      have hb : a y ^ 2 ≤ step (X k) := (pow_le_pow_left₀ (a_pos y).le
        (a_anti (h k).le) 2).trans ((step_spec k).bounds (X_ge k)).1
      rw [X, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih hb
  obtain ⟨k, hk⟩ := exists_nat_gt (y / a y ^ 2)
  exact ((div_lt_iff₀ (pow_pos (a_pos y) 2)).mp hk).not_ge ((hl k).trans (h k).le)

end VariableEliminationMethod.Escape
