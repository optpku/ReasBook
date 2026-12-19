/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_6_1
import ReasLib.Optimization.Problems.ConvexComposite.ModelDecrease
import ReasLib.Analysis.Calculus.ClarkeDifferential.ConvexComposite

noncomputable section

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)

-- Layer triage:
-- * source-facing new owner here: `compositeNonsmoothChi`, `compositeNonsmoothPsiValueSet`,
--   `compositeNonsmoothPsi`
-- * reused core mathlib directional-derivative owner: `HasDerivWithinAt` on `Set.Ici 0`
-- * reused core/canonical Section 14.6 owners from `Lemma_14_6_1`:
--   `subdifferential`, `compositeNonsmoothJacobianTranspose`,
--   `compositeNonsmoothDirectionalValueSet`, `compositeNonsmoothDF`
-- * reused earlier Chapter 14 owner via `Lemma_14_6_1`: `subdifferential` from
--   `Algorithm_14_3_1`

#check @_root_.compositeNonsmoothChi

#check @_root_.compositeNonsmoothChi_apply

#check @_root_.compositeNonsmoothPsiValueSet

#check @_root_.mem_compositeNonsmoothPsiValueSet_iff

#check @_root_.compositeNonsmoothPsi

#check @_root_.compositeNonsmoothPsi_eq_sSup

#check @_root_.compositeNonsmoothChi_eq_sub_fderiv

/-- Helper for Chapter14 Lemma 14.6.2: the directional-value set for `DF(x, d)` is nonempty and
bounded above once the outer function is convex. -/
theorem compositeNonsmoothDirectionalValueSet_nonempty_bddAbove
    (h : ValuePoint → ℝ) (f : Point → ValuePoint)
    (x d : Point)
    (h_convex : ConvexOn ℝ Set.univ h) :
    (compositeNonsmoothDirectionalValueSet h f x d).Nonempty ∧
      BddAbove (compositeNonsmoothDirectionalValueSet h f x d) := by
  let evalSet : Set ℝ :=
    (fun ξ : StrongDual ℝ ValuePoint ↦ ξ ((fderiv ℝ f x) d)) '' subdifferentialAt h (f x)
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have h_subdiff_nonempty : (subdifferentialAt h (f x)).Nonempty := by
    -- Convexity lets us identify the nonempty Clarke differential with the convex subdifferential.
    rcases clarkeDifferential_nonempty_of_locallyLipschitzAt h (f x) h_outer_local with ⟨ξ, hξ⟩
    refine ⟨ξ, ?_⟩
    simpa [clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
      h (f x) h_convex h_outer_local] using hξ
  have h_eval_nonempty : evalSet.Nonempty := by
    -- Evaluating any subgradient witness on the derivative direction produces a support value.
    rcases h_subdiff_nonempty with ⟨ξ, hξ⟩
    exact ⟨ξ ((fderiv ℝ f x) d), ⟨ξ, hξ, rfl⟩⟩
  have h_eval_bdd : BddAbove evalSet := by
    -- Every subgradient evaluation is controlled by the convex one-sided directional derivative.
    refine ⟨oneSidedDirectionalDeriv h (f x) ((fderiv ℝ f x) d), ?_⟩
    rintro r ⟨ξ, hξ, rfl⟩
    exact
      (mem_subdifferential_iff_le_oneSidedDirectionalDeriv_of_convexOn
        h (f x) h_convex ξ).1 hξ ((fderiv ℝ f x) d)
  have h_eval :
      compositeNonsmoothDirectionalValueSet h f x d = evalSet :=
    compositeNonsmoothDirectionalValueSet_eq_image_subdifferentialEval_fderiv h f x d
  constructor
  · simpa [h_eval] using h_eval_nonempty
  · simpa [h_eval] using h_eval_bdd

#check @_root_.compositeNonsmoothDF_eq_clarkeDirectionalDerivReal

#check @_root_.compositeNonsmoothDF_smul_nonneg

/-- Helper for Chapter14 Lemma 14.6.2: for fixed `x`, the map `d ↦ χ(x, d)` is continuous. -/
theorem continuous_compositeNonsmoothChi
    (h : ValuePoint → ℝ) (f : Point → ValuePoint)
    (x : Point)
    (h_convex : ConvexOn ℝ Set.univ h) :
    Continuous (fun d : Point ↦ compositeNonsmoothChi h f x d) := by
  have h_cont : Continuous h := by
    -- A convex function on the whole finite-dimensional space is continuous everywhere.
    rw [continuous_iff_continuousAt]
    intro y
    simpa [continuousWithinAt_univ] using (h_convex.continuousOn isOpen_univ y (by simp))
  have h_affine :
      Continuous (fun d : Point ↦ f x + (fderiv ℝ f x) d) := by
    -- The Fréchet derivative at the fixed base point is a continuous linear map in `d`.
    have h_linear : Continuous (fun d : Point ↦ (fderiv ℝ f x) d) :=
      ContinuousLinearMap.continuous (fderiv ℝ f x)
    exact continuous_const.add h_linear
  have h_model :
      Continuous (fun d : Point ↦ h (f x) - h (f x + (fderiv ℝ f x) d)) :=
    continuous_const.sub (h_cont.comp h_affine)
  -- Rewrite `χ` to its affine/derivative normal form and then use continuity of the model form.
  convert h_model using 1
  ext d
  rw [compositeNonsmoothChi_eq_sub_fderiv]

#check @_root_.exists_isMaxOn_compositeNonsmoothChi_closedBall

/-- Helper for Chapter14 Lemma 14.6.2: the affine Fréchet-derivative step respects convex
combinations in the direction variable. -/
theorem compositeNonsmoothAffineStep_convexCombination
    (f : Point → ValuePoint) (x d₁ d₂ : Point) {a b : ℝ}
    (hab : a + b = 1) :
    f x + (fderiv ℝ f x) (a • d₁ + b • d₂) =
      a • (f x + (fderiv ℝ f x) d₁) + b • (f x + (fderiv ℝ f x) d₂) := by
  -- Expand the derivative across the convex combination and collect the constant base point.
  calc
    f x + (fderiv ℝ f x) (a • d₁ + b • d₂)
      = (1 : ℝ) • f x + (a • ((fderiv ℝ f x) d₁) + b • ((fderiv ℝ f x) d₂)) := by
          simp [map_add, map_smul]
    _ = (a + b) • f x + (a • ((fderiv ℝ f x) d₁) + b • ((fderiv ℝ f x) d₂)) := by
          rw [← hab]
    _ = a • (f x + (fderiv ℝ f x) d₁) + b • (f x + (fderiv ℝ f x) d₂) := by
          simp [smul_add, add_smul, add_assoc, add_left_comm]

#check @_root_.compositeNonsmoothChi_ray_eq_sub_fderiv_smul

#check @_root_.compositeNonsmoothPsi_eq_sSup_image_closedBall

#check @_root_.compositeNonsmoothPsi_eq_compositeNonsmoothChi_of_isMaxOn_closedBall

#check @_root_.compositeNonsmoothChi_le_compositeNonsmoothPsi_of_mem_closedBall

#check @_root_.compositeNonsmoothChi_le_neg_compositeNonsmoothDF

#check @_root_.continuous_compositeNonsmoothChi_uncurry

#check @_root_.compositeNonsmoothDF_isLUB

#check @_root_.compositeNonsmoothChi_concaveOn

#check @_root_.compositeNonsmoothChi_hasRightDirectionalDerivAt_zero

#check @_root_.zero_le_compositeNonsmoothPsi

#check @_root_.compositeNonsmoothPsi_one_eq_zero_iff_stationaryCondition

#check @_root_.compositeNonsmoothPsi_concaveOn

#check @_root_.continuous_compositeNonsmoothPsi

#check @_root_.compositeNonsmoothChiPsiBasicProperties

#print axioms compositeNonsmoothJacobianTranspose
#print axioms compositeNonsmoothChi
#print axioms compositeNonsmoothPsiValueSet
#print axioms compositeNonsmoothPsi
#print axioms compositeNonsmoothDirectionalValueSet
#print axioms compositeNonsmoothDF

end
