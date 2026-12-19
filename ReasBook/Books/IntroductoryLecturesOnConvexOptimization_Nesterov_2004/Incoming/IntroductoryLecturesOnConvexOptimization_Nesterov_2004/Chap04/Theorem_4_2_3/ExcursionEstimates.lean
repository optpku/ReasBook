/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint inequalities valid at finite indices
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

open Real

theorem weight_ratio {k : ℕ} (hk : 1 ≤ k) : weight k = 3/(k:ℝ)*mass k := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div,mass_weight,mul_comm (k:ℝ),mul_div_cancel_right₀ _ this.ne']

theorem upper_error {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv : 0 ≤ v) :
    2/3*v+weight k*v ≤ 4/(k:ℝ)*v*mass k := by
  have : (0:ℝ) < k := by exact_mod_cast hk
  rw [weight_ratio hk]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (mass_ge hk) hv,mul_nonneg this.le hv]

namespace Trial

variable (t : Trial) {k : ℕ}

theorem before (hp : 0 < t.p) (hk : 1 ≤ t.K) :
    2/3*t.V t.K + (t.K:ℝ)*t.d/4 - 4/(t.K:ℝ)*t.V t.K ≤ t.X t.K ∧
    t.X t.K ≤ 2/3*t.V t.K + ((t.K:ℝ)+7)*t.d/4 := by
  have hm := mass_pos hk
  have h₁ : (1:ℝ) ≤ mass t.K := by simpa using mass_mono.monotone hk
  have hv := t.V_pos t.K
  have he : t.leftError t.K = t.p *
      (2/3*(mass t.K-1)*t.V t.K-mass t.K*t.X t.K+(total t.K-1+√2)*t.d) := by
    rw [leftError,pow_succ _ 2,t.square (t.S_pos hp.le hk le_rfl),t.S_left le_rfl]
    ring
  obtain ⟨hl,hr⟩ := t.left_bounds hp.le hk le_rfl
  rw [he] at hl hr
  rw [mul_assoc t.p (weight t.K),mul_le_mul_iff_right₀ hp] at hr
  replace hl := nonneg_of_mul_nonneg_right hl hp
  have hd := t.d_pos
  have hs : 1 ≤ √2 := by norm_num
  have ht : √2 ≤ 2 := by norm_num
  unfold total at hl hr
  constructor
  · apply (mul_le_mul_iff_left₀ hm).mp
    linarith only [hr,upper_error hk hv,mul_le_mul_of_nonneg_right hs hd,mul_nonneg hm.le hd]
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hl,hv,mul_le_mul_of_nonneg_right ht hd,mul_le_mul_of_nonneg_right h₁ hd]

def mean (v w : ℝ) := 2/3*(v+w^2/(v+w))

theorem mean_pos {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ mean v w := by
  unfold mean
  positivity

theorem mean_eq {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    2/3*(v^3-w^3) = (v^2-w^2) * mean v w := by
  rcases (add_nonneg hv hw).eq_or_lt with he|he
  · rw [show v=0 by linarith only [hv,hw,he],show w=0 by linarith only [hv,hw,he]]
    norm_num
  unfold mean
  field_simp
  ring

theorem after (hq : 0 < t.q) (ht : 1 ≤ t.K) (hi : t.K ≤ k) (hs : 0 ≤ t.S k) :
    let r := mean (t.V t.K) (t.V k)
    let y := mass t.K/mass k*t.X t.K + (1-mass t.K/mass k)*r
    y-((k:ℝ)+3)*t.e/4 ≤ t.X k ∧
    t.X k ≤ y+3/(k:ℝ)*t.V t.K := by
  dsimp only
  have hk := ht.trans hi
  have hm := mass_pos hk
  have hv := t.V_pos t.K
  have hw := t.V_pos k
  have he : t.rightError k = t.q *
      (mass k*t.X k-mass t.K*t.X t.K + (total k-total t.K)*t.e
        - (mass k-mass t.K)*mean (t.V t.K) (t.V k)) := by
    rw [rightError,mean_eq hv hw,t.square (hs.trans (t.falling hq.le le_rfl hi)),
      t.square hs,t.S_left le_rfl,t.S_right hi]
    ring
  obtain ⟨hl,hr⟩ := t.right_bounds hq.le ht hi hs
  rw [he] at hl hr
  rw [mul_assoc t.q (weight k),mul_le_mul_iff_right₀ hq] at hr
  replace hl := nonneg_of_mul_nonneg_right hl hq
  have hd := t.e_pos
  have ht' : 0 ≤ total t.K := by unfold total; have := mass_pos ht; positivity
  have hi' : total t.K ≤ total k := by
    unfold total
    exact div_le_div_of_nonneg_right (mul_le_mul (mass_mono.monotone hi)
      (by gcongr) (by positivity) hm.le) (by norm_num)
  have hw' := mul_nonneg (weight_pos k).le hw
  rw [weight_ratio hk] at hr hw'
  have ha : (mass t.K/mass k)*mass k=mass t.K := div_mul_cancel₀ _ hm.ne'
  have hb := congrArg (fun y => y*t.X t.K) ha
  have hc := congrArg (fun y => y*mean (t.V t.K) (t.V k)) ha
  constructor
  · apply (mul_le_mul_iff_left₀ hm).mp
    rw [show total k = mass k*((k:ℝ)+3)/4 from rfl] at hl
    linarith only [hl,mul_nonneg ht' hd,hb,hc]
  apply (mul_le_mul_iff_left₀ hm).mp
  linarith only [hr,hw',mul_le_mul_of_nonneg_right hi' hd,hb,hc]

end Trial

end AcceleratedCubic.Excursion
