/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_26.ResidualWitness

/-! # The three unfinished residual inequalities in Theorem 2.26 are false -/

noncomputable section
namespace TypeIResidual

open scoped Gradient MinGradientNormAlongIterates

theorem not_monotoneConstantStepSchemeIA_chooseXWeightedRawSummand_nonpos :
    ¬ (∀ {L : NNReal} {f : ℝ → ℝ}
    (_hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : ℝ, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : ℝ)
    (_hxStar : IsMinOn f Set.univ xStar)
    (x0 : ℝ)
    {m T : ℕ}
    (hL : 0 < (L : ℝ))
    (_hmT : m < T)
    (_hsel :
      f ((monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme
          f L x0 hL hgrad hgrad_lipschitz) m) ≤
        f (monotoneConstantStepSchemeIAXHat f L x0 (m + 1))),
    let method :=
      monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme f L x0 hL hgrad hgrad_lipschitz
    let g0 : ℝ := g[f; monotoneConstantStepSchemeIAX f L x0; 0, T | Nat.zero_le T]
    (16 / method.alpha m ^ (2 : ℕ)) *
        (‖∇ f (method.y m)‖ ^ (2 : ℕ) +
          (3 - method.alpha m ^ (2 : ℕ)) * g0 ^ (2 : ℕ) -
          2 * (L : ℝ) * method.alpha m *
            inner ℝ (∇ f (method.y m)) (method.v m - xStar)) ≤
      0) := by
  intro h
  have hh := h convex has_grad lip 0 minimum start (m := 13) (T := 14)
    (by norm_num) (by decide) choose13.1
  have ha := (alpha_mem 13).1
  exact (mul_pos (by positivity : 0 < 16 / A 13 ^ 2) late_strict).not_ge hh

theorem not_monotoneConstantStepSchemeIA_chooseXHatRepackedSurface_lower_bound :
    ¬ (∀ {L : NNReal} {f : ℝ → ℝ}
    (xStar : ℝ)
    (x0 : ℝ)
    {m T : ℕ}
    (hL : 0 < (L : ℝ))
    (hgrad : ∀ x : ℝ, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (_hxStar : IsMinOn f Set.univ xStar)
    (_hmT : m < T)
    (_hsel :
      ¬ f ((monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme
            f L x0 hL hgrad hgrad_lipschitz) m) ≤
          f (monotoneConstantStepSchemeIAXHat f L x0 (m + 1))),
    let method :=
      monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme f L x0 hL hgrad hgrad_lipschitz
    let g0 : ℝ := g[f; monotoneConstantStepSchemeIAX f L x0; 0, T | Nat.zero_le T]
    2 * (L : ℝ) * (f (method.y m) - f (monotoneConstantStepSchemeIAXHat f L x0 (m + 1))) +
        2 * (L : ℝ) * method.alpha m *
          (f (monotoneConstantStepSchemeIAXHat f L x0 (m + 1)) - f xStar) +
        2 * (L : ℝ) * (1 - method.alpha m) *
          (f (monotoneConstantStepSchemeIAXHat f L x0 (m + 1)) - f (method m)) +
        (1 - method.alpha m) *
          ‖∇ f (method m) - ∇ f (method.y m)‖ ^ (2 : ℕ) +
        method.alpha m * ‖∇ f (method.y m)‖ ^ (2 : ℕ) ≥
      ‖∇ f (method.y m)‖ ^ (2 : ℕ) +
        (3 - method.alpha m ^ (2 : ℕ)) * g0 ^ (2 : ℕ) -
          ((2 * (L : ℝ)) * (1 - method.alpha m)) *
            (f (method.x (m + 1)) - f (method m))) := by
  intro h
  have hh := h (f := F) (L := 1) 0 start (m := 2) (T := 3)
    (by norm_num) has_grad lip minimum (by decide) choose2.1
  change 2 * 1 * (F (Y 2) - F (trial 2)) + 2 * 1 * A 2 * (F (trial 2) - F 0) +
      2 * 1 * (1 - A 2) * (F (trial 2) - F (X 2)) +
      (1 - A 2) * ‖∇ F (X 2) - ∇ F (Y 2)‖ ^ 2 + A 2 * ‖∇ F (Y 2)‖ ^ 2 ≥
    ‖∇ F (Y 2)‖^2 + (3 - A 2 ^ 2) * G 3 ^ 2 -
      2 * 1 * (1 - A 2) * (F (X 3) - F (X 2)) at hh
  have hf : F 0 = 0 := by norm_num [F,clip,c]
  have hx : 1 ≤ X 2 := le_trans (by norm_num [row2]) step2.x.1
  have hy : 1 ≤ Y 2 := (by norm_num : (1:ℝ) ≤ 2).trans choose2.2.1
  have hw := early_strict
  rw [grad,grad,clip_pos hx,clip_pos hy,sub_self,norm_zero,norm_one,
    hf,F_high hx,F_high hy] at hh
  rw [grad,clip_pos hy,Real.inner_apply,sub_zero,norm_one,F_high hx] at hw
  linarith only [hh,hw,y_eq 2]

theorem not_monotoneConstantStepSchemeIA_chooseXHatWeightedRawSummand_le_iterateDrop :
    ¬ (∀ {L : NNReal} {f : ℝ → ℝ}
    (_hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : ℝ, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : ℝ)
    (_hxStar : IsMinOn f Set.univ xStar)
    (x0 : ℝ)
    {m T : ℕ}
    (hL : 0 < (L : ℝ))
    (_hmT : m < T)
    (_hsel :
      ¬ f ((monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme
            f L x0 hL hgrad hgrad_lipschitz) m) ≤
          f (monotoneConstantStepSchemeIAXHat f L x0 (m + 1))),
    let method :=
      monotoneConstantStepSchemeIAToGeneralOptimalMethodScheme f L x0 hL hgrad hgrad_lipschitz
    let g0 : ℝ := g[f; monotoneConstantStepSchemeIAX f L x0; 0, T | Nat.zero_le T]
    (16 / method.alpha m ^ (2 : ℕ)) *
        (‖∇ f (method.y m)‖ ^ (2 : ℕ) +
          (3 - method.alpha m ^ (2 : ℕ)) * g0 ^ (2 : ℕ) -
          2 * (L : ℝ) * method.alpha m *
            inner ℝ (∇ f (method.y m)) (method.v m - xStar)) ≤
      ((16 / method.alpha m ^ (2 : ℕ)) * (2 * (L : ℝ)) * (1 - method.alpha m)) *
        (f (method.x (m + 1)) - f (method m))) := by
  intro h
  have hh := h convex has_grad lip 0 minimum start (m := 2) (T := 3)
    (by norm_num) (by decide) choose2.1
  have ha := (alpha_mem 2).1
  have hf := mul_lt_mul_of_pos_left early_strict (by positivity : 0 < 16 / A 2 ^ 2)
  rw [show 16 / A 2 ^ 2 * (2 * (1 - A 2) * (F (X 3) - F (X 2))) =
    16 / A 2 ^ 2 * (2 * 1) * (1 - A 2) * (F (X 3) - F (X 2)) by ring] at hf
  exact hf.not_ge hh

end TypeIResidual
