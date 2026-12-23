/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_18
import ReasLib.Analysis.MetricSpace.PointwiseGrowth
import ReasLib.Analysis.Convex.Subdifferential.Localization

universe u

/- Source-facing Lean notation for the textbook growth profile `ω_f(xBar; t)`. -/
scoped[PointwiseGrowthFunction] notation:max "ω[" f ";" xBar "]" =>
  pointwiseGrowthFunction f xBar

/- Source-facing Lean notation for the textbook localization measure `v_f(xBar; x)`, with the
chosen subgradient selection `g` supplying the formalized owner data. -/
scoped[SubgradientLocalizationMeasure] notation:max "v[" g ";" xBar "]" =>
  subgradientLocalizationMeasure g xBar

open scoped PointwiseGrowthFunction SubgradientLocalizationMeasure

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2_1.lean
Formula (3.2.11) bounds the increment by pointwise growth at the signed localization radius.
-/
#check (@_root_.sub_le_pointwiseGrowthFunction_of_localizationMeasure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} (xBar x : V),
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      ((f x - f xBar : ℝ) : WithTop ℝ) ≤ ω[f; xBar] (v[g; xBar] x))

/- Formula (3.2.12) uses the Lipschitz constant and the positive part of the signed radius. -/
#check (@_root_.sub_le_lipschitz_mul_max_localizationMeasure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} {R : ℝ} {M : NNReal} (xBar x : V),
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      LipschitzOnWith M f (Metric.closedBall xBar R) →
      v[g; xBar] x ≤ R →
      f x - f xBar ≤ (M : ℝ) * max (v[g; xBar] x) 0)

#check (@_root_.pointwiseGrowthFunction :
  ∀ {X : Type u} [MetricSpace X], (X → ℝ) → X → ℝ → WithTop ℝ)

#check (@_root_.pointwiseGrowthFunction_eq_zero_of_neg :
  ∀ {X : Type u} [MetricSpace X] {f : X → ℝ} {xBar : X} {t : ℝ},
    t < 0 → ω[f; xBar] t = 0)

#check (@_root_.subgradientLocalizationMeasure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → V) → V → V → ℝ)

#check (@_root_.subgradientLocalizationMeasure_eq_zero_of_eq_zero :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : V → V} {xBar x : V},
    g x = 0 → v[g; xBar] x = 0)

#check (@_root_.subgradientLocalizationMeasure_eq_inner_div_norm_of_ne_zero :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : V → V} {xBar x : V},
    g x ≠ 0 → v[g; xBar] x = inner ℝ (g x) (x - xBar) / ‖g x‖)

#check (@_root_.subgradientLocalizationMeasure_nonneg_of_isSubgradientAt :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} {xBar x : V},
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      f xBar ≤ f x → 0 ≤ v[g; xBar] x)

#check (@_root_.subgradient_gap_le_inner_sub :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} {xBar x : V},
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      f x - f xBar ≤ inner ℝ (g x) (x - xBar))

#check (@_root_.pointwiseGrowthFunction_nonneg_of_nonneg_radius :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {xBar : V} {t : ℝ},
    0 ≤ t → ((0 : ℝ) : WithTop ℝ) ≤ ω[f; xBar] t)

#check (@_root_.exists_localization_contact_point :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} {xBar x : V},
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      g x ≠ 0 → 0 ≤ v[g; xBar] x →
      ∃ yBar : V, yBar ∈ Metric.closedBall xBar (v[g; xBar] x) ∧ f x ≤ f yBar)
