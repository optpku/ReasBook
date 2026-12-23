/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.LowerModel

open scoped BigOperators

universe u v

/- The finite sum of bundled affine maps represents the weighted affine model.
The optimization bounds use the least value of the model on the feasible set.
When the objective also attains its minimum, `IsLeast.csInf_eq` identifies its
least value with the infimum. -/

#check (_root_.AffineMap.sum_smul_apply :
  ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (α : ι → ℝ) (ℓ : ι → E →ᵃ[ℝ] ℝ) (x : E),
      (∑ i, α i • ℓ i) x = ∑ i, α i * ℓ i x)

#check (_root_.AffineMap.le_csInf_add_of_lower_model :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {f : E → ℝ} (model : E →ᵃ[ℝ] ℝ)
    (h_lower : ∀ x, x ∈ P → model x ≤ f x)
    {xAgg xN : E} {rN : ℝ}
    (hmodel_min : IsLeast (model '' P) (model xAgg))
    (happrox : f xN ≤ model xAgg + rN),
      f xN ≤ sInf (f '' P) + rN)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_27.lean
The objective-value bound from a weighted affine lower model. -/
#check (_root_.AffineMap.le_csInf_add_of_sum_smul_lower_model :
  ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {f : E → ℝ}
    (α : ι → ℝ) (ℓ : ι → E →ᵃ[ℝ] ℝ)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (h_lower : ∀ i x, x ∈ P → ℓ i x ≤ f x)
    {xAgg xN : E} {rN : ℝ}
    (hagg_min : IsLeast (((∑ i, α i • ℓ i : E →ᵃ[ℝ] ℝ) '' P)) ((∑ i, α i • ℓ i) xAgg))
    (happrox : f xN ≤ (∑ i, α i • ℓ i) xAgg + rN),
      f xN ≤ sInf (f '' P) + rN)

#check (_root_.AffineMap.le_min_add_of_lower_model :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {f : E → ℝ} (model : E →ᵃ[ℝ] ℝ)
    (h_lower : ∀ x, x ∈ P → model x ≤ f x)
    {xAgg xN xStar : E} {rN : ℝ}
    (hmodel_min : IsLeast (model '' P) (model xAgg))
    (happrox : f xN ≤ model xAgg + rN)
    (hf_min : IsLeast (f '' P) (f xStar)),
      f xN ≤ f xStar + rN)

#check (_root_.AffineMap.le_min_add_of_sum_smul_lower_model :
  ∀ {ι : Type v} [Fintype ι]
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    {P : Set E} {f : E → ℝ}
    (α : ι → ℝ) (ℓ : ι → E →ᵃ[ℝ] ℝ)
    (hα_nonneg : ∀ i, 0 ≤ α i) (hα_sum : ∑ i, α i = 1)
    (h_lower : ∀ i x, x ∈ P → ℓ i x ≤ f x)
    {xAgg xN xStar : E} {rN : ℝ}
    (hagg_min : IsLeast (((∑ i, α i • ℓ i : E →ᵃ[ℝ] ℝ) '' P)) ((∑ i, α i • ℓ i) xAgg))
    (happrox : f xN ≤ (∑ i, α i • ℓ i) xAgg + rN)
    (hf_min : IsLeast (f '' P) (f xStar)),
      f xN ≤ f xStar + rN)
