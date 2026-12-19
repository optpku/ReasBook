/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_26.ResidualTable

/-! # Positive residuals for both branches of the monotone selection rule -/

noncomputable section
namespace TypeIResidual

open scoped Gradient MinGradientNormAlongIterates

variable {n : ℕ} {s : Cell}

lemma Holds.high (h : Holds n s) (hx : 1 ≤ s.x) : 1 ≤ ‖∇ F (X n)‖ := by
  rw [grad,clip_pos (hx.trans h.x.1),norm_one]

lemma Holds.low (h : Holds n s) (hx : s.x' ≤ -c) : c ≤ ‖∇ F (X n)‖ := by
  rw [grad,clip_neg (h.x.2.trans hx),norm_neg,Real.norm_eq_abs]
  exact le_abs_self _

lemma Holds.small (h : Holds n s) (hx : c ≤ s.x) (hx' : s.x' ≤ 1) :
    c ≤ ‖∇ F (X n)‖ := by
  have hp : -c ≤ X n := (by norm_num [c] : -c ≤ c).trans (hx.trans h.x.1)
  rw [grad,clip, min_eq_left (h.x.2.trans hx'),max_eq_right hp, Real.norm_eq_abs]
  exact (hx.trans h.x.1).trans (le_abs_self _)

lemma Holds.weight (h : Holds n s) {w : ℝ} (hw : 0 < w) (he : 1 ≤ w*s.t) : A n ≤ w := by
  apply le_of_mul_le_mul_left _ (t_pos n)
  rw [t_mul,mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_left h.t.1 hw.le)

def G (n : ℕ) := minGradientNormAlongIterates F X 0 n (Nat.zero_le _)

lemma early : 1 ≤ G 3 := by
  unfold G minGradientNormAlongIterates
  apply Finset.le_inf'
  intro i hi
  obtain ⟨_,hi⟩ := Finset.mem_Icc.mp hi
  interval_cases i
  · exact step0.high (by norm_num [row0])
  · exact step1.high (by norm_num [row1])
  · exact step2.high (by norm_num [row2])
  · exact step3.high (by norm_num [row3])

theorem choose13 : F (X 13) ≤ F (trial 13) ∧ Y 13 ≤ -c ∧ X 14 = X 13 + c :=
  step13.left (by norm_num [Cell.Left,row13,c])

theorem choose2 : ¬ F (X 2) ≤ F (trial 2) ∧ Y 2 ≥ 2 ∧ X 3 = Y 2 - 2 :=
  step2.right (by norm_num [Cell.Right,row2])

lemma late : c ≤ G 14 := by
  unfold G minGradientNormAlongIterates
  apply Finset.le_inf'
  intro i hi
  obtain ⟨_,hi⟩ := Finset.mem_Icc.mp hi
  have hc : c ≤ 1 := by norm_num [c]
  interval_cases i
  · exact hc.trans (step0.high (by norm_num [row0]))
  · exact hc.trans (step1.high (by norm_num [row1]))
  · exact hc.trans (step2.high (by norm_num [row2]))
  · exact hc.trans (step3.high (by norm_num [row3]))
  · exact hc.trans (step4.high (by norm_num [row4]))
  · exact step5.small (by norm_num [row5,c]) (by norm_num [row5])
  · exact step6.low (by norm_num [row6,c])
  · exact step7.low (by norm_num [row7,c])
  · exact step8.low (by norm_num [row8,c])
  · exact step9.low (by norm_num [row9,c])
  · exact step10.low (by norm_num [row10,c])
  · exact step11.low (by norm_num [row11,c])
  · exact step12.low (by norm_num [row12,c])
  · exact step13.low (by norm_num [row13,c])
  · have hl : X 14 ≤ -c := by
      rw [choose13.2.2]
      exact (add_le_add_left step13.x.2 _).trans (by norm_num [row13,c])
    rw [grad,clip_neg hl, norm_neg,Real.norm_eq_abs]
    exact le_abs_self _

theorem late_strict :
    0 < ‖∇ F (Y 13)‖ ^ 2 + (3 - A 13 ^ 2) * G 14 ^ 2 -
      2 * 1 * A 13 * inner ℝ (∇ F (Y 13)) (V 13 - 0) := by
  rw [grad,clip_neg choose13.2.1,norm_neg,Real.norm_eq_abs,abs_of_pos (by norm_num [c] : 0 < c),
    Real.inner_apply,sub_zero]
  have h₁ := step13.weight (w := 0.122) (by norm_num) (by norm_num [row13])
  have h₂ : -0.521 ≤ V 13 := le_trans (by norm_num [row13]) step13.v.1
  have ha := (alpha_mem 13).1
  have h₃ := pow_le_pow_left₀ ha.le h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ c by norm_num [c]) late 2) (show 0 ≤ 3 - A 13 ^ 2 by linarith only [h₃])
  unfold c at *
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₂ ha.le,h₁]

theorem early_strict :
    2 * (1 - A 2) * (F (X 3) - F (X 2)) <
      ‖∇ F (Y 2)‖ ^ 2 + (3 - A 2 ^ 2) * G 3 ^ 2 -
      2 * 1 * A 2 * inner ℝ (∇ F (Y 2)) (V 2 - 0) := by
  have ha := (alpha_mem 2).1
  have h₁ := step2.weight (w := 0.413) (by norm_num) (by norm_num [row2])
  have h₂ : V 2 ≤ 6.83 := step2.v.2.trans (by norm_num [row2])
  have h₃ := pow_le_pow_left₀ ha.le h₁ 2
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one early 2)
    (show 0 ≤ 3 - A 2 ^ 2 by linarith only [h₃])
  have hx : 6.34 ≤ X 2 := le_trans (by norm_num [row2]) step2.x.1
  have hy : X 3 ≤ 4.55 := step3.x.2.trans (by norm_num [row3])
  have hz : 1 ≤ X 3 := le_trans (by norm_num [row3]) step3.x.1
  have ht : 1 ≤ Y 2 := (by norm_num : (1:ℝ) ≤ 2).trans choose2.2.1
  rw [grad,clip_pos ht,norm_one,Real.inner_apply,sub_zero,F_high hz,
    F_high (le_trans (by norm_num) hx)]
  linarith only [h₁,h₃,h₄,mul_le_mul_of_nonneg_left h₂ ha.le,
    mul_le_mul_of_nonneg_left (sub_le_sub hy hx) (sub_nonneg.mpr (alpha_mem 2).2.le)]

end TypeIResidual
