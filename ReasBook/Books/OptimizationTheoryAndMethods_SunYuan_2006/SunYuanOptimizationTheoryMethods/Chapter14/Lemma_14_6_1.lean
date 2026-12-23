/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter14.EuclideanSubgradient
import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_3
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_1
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_4
import SunYuanOptimizationTheoryMethods.Chapter14.Lemma_14_1_6
import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_6_extra_1
import ReasLib.Analysis.MetricSpace.Lipschitz
import ReasLib.Analysis.Calculus.ClarkeDifferential.ConvexComposite
import ReasLib.Analysis.Calculus.FDeriv.Matrix
import ReasLib.Analysis.Convex.Lipschitz
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ValuePoint" => EuclideanSpace ℝ (Fin m)
local notation "JacobianTranspose" => Matrix (Fin n) (Fin m) ℝ

-- Domain-style sampling:
-- * primary domain: Section 14.6 composite first-order models;
-- * inspected canonical surfaces: `clarkeDirectionalDeriv`, `clarkeDifferential`,
--   `CompositeNonsmoothOptimizationProblem`,
--   the chapter's convex subdifferential owner `∂`, and the Euclidean bridge
--   `Chapter14.IsSubgradientAt`;
-- * source-facing owners kept here: the Jacobian-transpose field, the directional-value set,
--   `compositeNonsmoothDF`, the owner-specialized model `problem.firstOrderModel`, and the
--   notation `DF[problem](x, d)`;
--   stationary-condition equivalence of Lemma 14.6.1;
-- * bridge/view: the identification of the Clarke generalized directional derivative of `h ∘ f`
--   with the source quantity `DF(x, d)`.

#check @_root_.compositeNonsmoothJacobianTranspose

#check @_root_.compositeNonsmoothJacobianTranspose_eq

#check @_root_.compositeNonsmoothDirectionalValueSet

recall _root_.mem_compositeNonsmoothDirectionalValueSet_iff (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x d : Point) (r : ℝ) :
    r ∈ compositeNonsmoothDirectionalValueSet h f x d ↔
      ∃ lam : ValuePoint,
        Chapter14.IsSubgradientAt h (f x) lam ∧
          inner ℝ d
            (WithLp.toLp 2 ((compositeNonsmoothJacobianTranspose f x).mulVec lam.ofLp)) = r

#check @_root_.compositeNonsmoothDirectionalValue_eq_subgradientEval_fderiv

/-- Helper for Chapter14 Lemma 14.6.1: membership in the source directional-value set is exactly
membership in the image of the convex subdifferential under evaluation on `(fderiv ℝ f x) d`. -/
theorem mem_compositeNonsmoothDirectionalValueSet_iff_exists_mem_subdifferential_eval_fderiv
    (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x d : Point) (r : ℝ) :
    r ∈ compositeNonsmoothDirectionalValueSet h f x d ↔
      ∃ ξ : StrongDual ℝ ValuePoint,
        ξ ∈ subdifferentialAt h (f x) ∧ ξ ((fderiv ℝ f x) d) = r := by
  constructor
  · intro hr
    rcases (mem_compositeNonsmoothDirectionalValueSet_iff h f x d r).mp hr with
      ⟨lam, hlam, hval⟩
    refine ⟨InnerProductSpace.toDual ℝ ValuePoint lam, ?_, ?_⟩
    · -- Rewrite the Euclidean subgradient witness as subdifferential membership.
      simpa [Chapter14.isSubgradientAt_iff_mem_subdifferential] using! hlam
    · -- Replace the source matrix pairing by the canonical dual evaluation.
      simpa [compositeNonsmoothDirectionalValue_eq_subgradientEval_fderiv] using hval
  · rintro ⟨ξ, hξ, hval⟩
    refine (mem_compositeNonsmoothDirectionalValueSet_iff h f x d r).mpr ?_
    refine ⟨(InnerProductSpace.toDual ℝ ValuePoint).symm ξ, ?_, ?_⟩
    · -- Recover the Euclidean subgradient vector from the Riesz-represented functional.
      change InnerProductSpace.toDual ℝ ValuePoint
        ((InnerProductSpace.toDual ℝ ValuePoint).symm ξ) ∈ subdifferentialAt h (f x)
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hξ
    · -- The canonical evaluation identity specializes back to the source matrix formula.
      simpa [compositeNonsmoothDirectionalValue_eq_subgradientEval_fderiv] using hval

/-- Helper for Chapter14 Lemma 14.6.1: the directional-value set is the image of the convex
subdifferential under the support-function evaluation `ξ ↦ ξ ((fderiv ℝ f x) d)`. -/
theorem compositeNonsmoothDirectionalValueSet_eq_image_subdifferentialEval_fderiv
    (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x d : Point) :
    compositeNonsmoothDirectionalValueSet h f x d =
      (fun ξ : StrongDual ℝ ValuePoint ↦ ξ ((fderiv ℝ f x) d)) ''
        subdifferentialAt h (f x) := by
  ext r
  constructor
  · intro hr
    rcases
      (mem_compositeNonsmoothDirectionalValueSet_iff_exists_mem_subdifferential_eval_fderiv
        h f x d r).mp hr with ⟨ξ, hξ, hξr⟩
    exact ⟨ξ, hξ, hξr⟩
  · rintro ⟨ξ, hξ, rfl⟩
    exact
      (mem_compositeNonsmoothDirectionalValueSet_iff_exists_mem_subdifferential_eval_fderiv
        h f x d (ξ ((fderiv ℝ f x) d))).mpr ⟨ξ, hξ, rfl⟩

#check @_root_.compositeNonsmoothDF

#check @_root_.compositeNonsmoothDF_eq_sSup

recall _root_.compositeNonsmoothDF_eq_sSup_image_subdifferentialEval_fderiv (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x d : Point) :
    compositeNonsmoothDF h f x d =
      sSup
        ((fun ξ : StrongDual ℝ ValuePoint ↦ ξ ((fderiv ℝ f x) d)) ''
          subdifferentialAt h (f x))

namespace CompositeNonsmoothOptimizationProblem

/-- The Section 14.6 first-order model `DF(x, d)` attached to a composite nonsmooth problem,
with Lean surface notation `DF[problem](x, d)`. -/
def firstOrderModel (problem : CompositeNonsmoothOptimizationProblem n m) (x d : Point) : ℝ :=
  compositeNonsmoothDF problem.outerFunction problem.smoothMap x d

/-- Unfolding `problem.firstOrderModel x d` recovers the raw Section 14.6 owner
`compositeNonsmoothDF problem.outerFunction problem.smoothMap x d`. -/
@[simp] theorem firstOrderModel_eq_compositeNonsmoothDF
    (problem : CompositeNonsmoothOptimizationProblem n m) (x d : Point) :
    problem.firstOrderModel x d =
      compositeNonsmoothDF problem.outerFunction problem.smoothMap x d :=
  rfl

end CompositeNonsmoothOptimizationProblem

/- The source notation `DF(x, d)` for a fixed composite problem is written in Lean as
`DF[problem](x, d)`. -/
scoped[SunYuanFirstOrder] notation:100 "DF[" problem "](" x ", " d ")" =>
  CompositeNonsmoothOptimizationProblem.firstOrderModel problem x d

open scoped SunYuanFirstOrder

#check @_root_.convexOn_univ_locallyLipschitzAt
example (h : ValuePoint → ℝ) (y : ValuePoint)
    (h_convex : ConvexOn ℝ Set.univ h) :
    LocallyLipschitzAt h y := by
  apply _root_.convexOn_univ_locallyLipschitzAt <;> assumption

#check @_root_.composite_locallyLipschitzAt
example (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x : Point)
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h) :
    LocallyLipschitzAt (h ∘ f) x := by
  apply _root_.composite_locallyLipschitzAt <;> assumption

/-- Helper for Chapter14 Lemma 14.6.1: composing the smooth inner map `f` with a fixed dual
functional `ξ` gives the scalar derivative `ξ.comp (fderiv ℝ f x)` at `x`. -/
theorem hasFDerivAt_dual_comp
    (f : Point → ValuePoint) (x : Point) (ξ : StrongDual ℝ ValuePoint)
    (h_contDiff : ContDiff ℝ 1 f) :
    HasFDerivAt (fun y : Point ↦ ξ (f y)) (ξ.comp (fderiv ℝ f x)) x := by
  -- Normalize the scalar map to the canonical composition `(fun z ↦ ξ z) ∘ f`.
  change HasFDerivAt ((fun z : ValuePoint ↦ ξ z) ∘ f) (ξ.comp (fderiv ℝ f x)) x
  -- Differentiate the outer continuous linear functional after the inner `C¹` map.
  exact (ContinuousLinearMap.hasFDerivAt ξ).comp x
    ((h_contDiff.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt)

/-- Helper for Chapter14 Lemma 14.6.1: the scalar pushforward `y ↦ ξ (f y)` is smooth, so its
real-valued Clarke directional derivative is exactly evaluation of `ξ` on the Fréchet
derivative of `f` at `x`. -/
theorem clarkeDirectionalDerivReal_dual_comp_eq_eval_fderiv
    (f : Point → ValuePoint) (x d : Point) (ξ : StrongDual ℝ ValuePoint)
    (h_contDiff : ContDiff ℝ 1 f) :
    clarkeDirectionalDerivReal (fun y : Point ↦ ξ (f y)) x d =
      ξ ((fderiv ℝ f x) d) := by
  have h_scalar_contDiff : ContDiff ℝ 1 (fun y : Point ↦ ξ (f y)) := by
    -- Normalize to the canonical composition before applying the `ContDiff` chain rule.
    change ContDiff ℝ 1 ((fun z : ValuePoint ↦ ξ z) ∘ f)
    exact ξ.contDiff.comp h_contDiff
  have h_scalar_local : LocallyLipschitzAt (fun y : Point ↦ ξ (f y)) x :=
    h_scalar_contDiff.contDiffAt.locallyLipschitzAt
  have h_fderiv : fderiv ℝ (fun y : Point ↦ ξ (f y)) x = ξ.comp (fderiv ℝ f x) := by
    -- Use the explicit scalar derivative adapter to pin down the singleton Clarke differential.
    simpa using (hasFDerivAt_dual_comp f x ξ h_contDiff).fderiv
  have h_singleton :
      ((fun η : StrongDual ℝ Point ↦ η d) ''
          clarkeDifferential (fun y : Point ↦ ξ (f y)) x) =
        ({ξ ((fderiv ℝ f x) d)} : Set ℝ) := by
    -- Exercise 14.3 collapses the Clarke differential of the smooth scalar map to one point.
    rw [clarkeDifferential_eq_singleton_fderiv_of_contDiff (fun y : Point ↦ ξ (f y)) x
      h_scalar_contDiff]
    ext r
    constructor
    · rintro ⟨η, hη, rfl⟩
      -- The image of a singleton differential is the singleton support value.
      rcases Set.mem_singleton_iff.mp hη with rfl
      simp [h_fderiv]
    · intro hr
      -- Conversely, the support value is realized by the unique Clarke differential element.
      rcases Set.mem_singleton_iff.mp hr with rfl
      refine ⟨fderiv ℝ (fun y : Point ↦ ξ (f y)) x, ?_, ?_⟩
      · simp
      · simp [h_fderiv]
  have h_mem :
      clarkeDirectionalDerivReal (fun y : Point ↦ ξ (f y)) x d ∈
        ({ξ ((fderiv ℝ f x) d)} : Set ℝ) := by
    -- Lemma 14.1.3 identifies the Clarke directional derivative with the maximal support value.
    simpa [h_singleton] using
      (clarkeDirectionalDeriv_isGreatest_image_clarkeDifferential_of_locallyLipschitzAt
        (fun y : Point ↦ ξ (f y)) x d h_scalar_local).1
  -- Read the unique point of the singleton support set as the desired scalar chain rule.
  exact Set.mem_singleton_iff.mp h_mem

#check @_root_.LocallyLipschitzAt.sub
example {u v : Point → ℝ} {x : Point}
    (hu : LocallyLipschitzAt u x) (hv : LocallyLipschitzAt v x) :
    LocallyLipschitzAt (fun y ↦ u y - v y) x := by
  apply _root_.LocallyLipschitzAt.sub <;> assumption

#check @_root_.subdifferential_pushforward_value_le_clarkeDirectionalDerivReal_comp
example (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x d : Point)
    (ξ : StrongDual ℝ ValuePoint)
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h)
    (hξ : ξ ∈ subdifferentialAt h (f x)) :
    ξ ((fderiv ℝ f x) d) ≤ clarkeDirectionalDerivReal (h ∘ f) x d := by
  apply _root_.subdifferential_pushforward_value_le_clarkeDirectionalDerivReal_comp <;> assumption

#check @_root_.pushforward_subgradient_mem_clarkeDifferential_comp
example (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x : Point)
    (ξ : StrongDual ℝ ValuePoint)
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h)
    (hξ : ξ ∈ subdifferentialAt h (f x)) :
    ξ.comp (fderiv ℝ f x) ∈ clarkeDifferential (h ∘ f) x := by
  apply _root_.pushforward_subgradient_mem_clarkeDifferential_comp <;> assumption

/-- Helper for Chapter14 Lemma 14.6.1: differentiating the `i`-th component of the smooth inner
map `f` is the same as evaluating `fderiv ℝ f x` at direction `d` and then reading the
`i`-th coordinate. -/
theorem fderiv_component_apply_eq
    (f : Point → ValuePoint) (x d : Point) (i : Fin m)
    (h_contDiff : ContDiff ℝ 1 f) :
    (fderiv ℝ (fun y : Point ↦ f y i) x) d = (fderiv ℝ f x d) i := by
  let coord : StrongDual ℝ ValuePoint :=
    InnerProductSpace.toDual ℝ ValuePoint (EuclideanSpace.single i (1 : ℝ))
  have h_coord_apply (v : ValuePoint) : coord v = v i := by
    simp [coord, EuclideanSpace.inner_single_left]
  have h_coord_fun : (fun y : Point ↦ coord (f y)) = fun y : Point ↦ f y i := by
    funext y
    exact h_coord_apply (f y)
  have h_coord_fderiv :
      fderiv ℝ (fun y : Point ↦ coord (f y)) x = coord.comp (fderiv ℝ f x) := by
    -- Differentiate the `i`-th coordinate functional after the smooth inner map.
    simpa using (hasFDerivAt_dual_comp f x coord h_contDiff).fderiv
  -- Evaluate the differentiated coordinate functional at `d`.
  rw [← h_coord_fun, h_coord_fderiv]
  simpa using h_coord_apply ((fderiv ℝ f x) d)

/-- Helper for Chapter14 Lemma 14.6.1: every chain-rule generator already evaluates to a value
bounded above by the source support quantity `DF(x, d)`. -/
theorem chainRuleGenerator_eval_le_compositeNonsmoothDF
    (h : ValuePoint → ℝ) (f : Point → ValuePoint) (x d : Point)
    (h_contDiff : ContDiff ℝ 1 f)
    (h_convex : ConvexOn ℝ Set.univ h)
    {η : WeakDual ℝ Point}
    (hη : η ∈ chainRuleGeneratorSet h f x) :
    η d ≤ compositeNonsmoothDF h f x d := by
  rcases hη with ⟨⟨ξ, ζ⟩, hpair, rfl⟩
  rcases hpair with ⟨hξ_clarke, hζ_mem⟩
  have h_outer_local : LocallyLipschitzAt h (f x) :=
    convexOn_univ_locallyLipschitzAt h (f x) h_convex
  have hξ_sub : ξ ∈ subdifferentialAt h (f x) := by
    -- Under convexity, the outer Clarke differential is exactly the convex subdifferential.
    simpa [clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
      h (f x) h_convex h_outer_local] using hξ_clarke
  let S : Set ℝ :=
    ((fun ξ : StrongDual ℝ ValuePoint ↦ ξ ((fderiv ℝ f x) d)) '' subdifferentialAt h (f x))
  have hS_bdd : BddAbove S := by
    refine ⟨clarkeDirectionalDerivReal h (f x) ((fderiv ℝ f x) d), ?_⟩
    intro r hr
    rcases hr with ⟨ξ', hξ'_sub, rfl⟩
    have hξ'_clarke : ξ' ∈ clarkeDifferential h (f x) := by
      simpa [clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
        h (f x) h_convex h_outer_local] using hξ'_sub
    exact
      (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
        h (f x) h_outer_local ξ').1 hξ'_clarke ((fderiv ℝ f x) d)
  have hξ_mem_S : ξ ((fderiv ℝ f x) d) ∈ S := by
    exact ⟨ξ, hξ_sub, rfl⟩
  have h_generator_eval :
      (StrongDual.toWeakDual
          (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)) d =
        ξ ((fderiv ℝ f x) d) := by
    -- Normalize the chain-rule generator by replacing each component Clarke subgradient with the
    -- actual derivative of that smooth coordinate map.
    calc
      (StrongDual.toWeakDual
          (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)) d
        = (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i) d := by
            rfl
      _ = ∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) * ζ i d := by
            let ev : StrongDual ℝ Point →ₗ[ℝ] ℝ :=
              { toFun := fun θ ↦ θ d
                map_add' := by intro θ₁ θ₂; rfl
                map_smul' := by intro c θ; rfl }
            change ev (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i) =
              ∑ i : Fin m, ev ((ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)
            rw [map_sum]
      _ = ∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) * (fderiv ℝ f x d) i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have h_component_contDiff : ContDiff ℝ 1 (fun y : Point ↦ f y i) := by
              exact ((contDiff_piLp (p := (2 : ENNReal))).1 h_contDiff) i
            have h_component_eq :
                ζ i = fderiv ℝ (fun y : Point ↦ f y i) x := by
              exact (mem_clarkeDifferential_iff_eq_fderiv_of_contDiff
                (fun y : Point ↦ f y i) x (ζ i) h_component_contDiff).1 (hζ_mem i)
            rw [h_component_eq, fderiv_component_apply_eq f x d i h_contDiff]
      _ = ξ ((fderiv ℝ f x) d) := by
            symm
            simpa using codomainDual_apply_eq_sum_single_coeff (n := m) ξ ((fderiv ℝ f x) d)
  -- The normalized generator value belongs to the support image defining `DF(x, d)`.
  calc
    (StrongDual.toWeakDual (∑ i : Fin m, (ξ (EuclideanSpace.single i (1 : ℝ))) • ζ i)) d
      = ξ ((fderiv ℝ f x) d) := h_generator_eval
    _ ≤ sSup S := by
          exact le_csSup hS_bdd hξ_mem_S
    _ = compositeNonsmoothDF h f x d := by
          rw [show S =
            ((fun ξ : StrongDual ℝ ValuePoint ↦ ξ ((fderiv ℝ f x) d)) ''
              subdifferentialAt h (f x) : Set ℝ) by rfl]
          rw [← compositeNonsmoothDF_eq_sSup_image_subdifferentialEval_fderiv]

#check @_root_.clarkeDirectionalDerivReal_comp_eq_compositeNonsmoothDF

#check @_root_.clarkeDirectionalDeriv_comp_eq_compositeNonsmoothDF

#check @_root_.compositeNonsmoothStationaryCondition_iff_nonneg_compositeNonsmoothDF

#check @_root_.zero_mem_clarkeDifferential_comp_iff_nonneg_compositeNonsmoothDF

namespace CompositeNonsmoothOptimizationProblem

/-- For a composite nonsmooth problem `problem`, the Clarke generalized directional derivative of
its objective agrees with the owner-specialized first-order model `DF[problem](x, d)`. -/
theorem clarkeDirectionalDeriv_eq_firstOrderModel
    (problem : CompositeNonsmoothOptimizationProblem n m) (x d : Point) :
    clarkeDirectionalDeriv problem x d = DF[problem](x, d) := by
  simpa [CompositeNonsmoothOptimizationProblem.objective,
    CompositeNonsmoothOptimizationProblem.firstOrderModel] using
    clarkeDirectionalDeriv_comp_eq_compositeNonsmoothDF
      problem.outerFunction problem.smoothMap x d
      problem.smoothMap_contDiff problem.outerFunction_convex

/-- For a composite nonsmooth problem `problem`, the Section 14.6 stationary condition for its
objective is equivalent to nonnegativity of the owner-specialized first-order model
`DF[problem](x, d)` in every direction. -/
theorem stationaryCondition_iff_nonneg_firstOrderModel
    (problem : CompositeNonsmoothOptimizationProblem n m) (x : Point) :
    (∀ d : Point, 0 ≤ clarkeDirectionalDeriv problem x d) ↔
      ∀ d : Point, 0 ≤ DF[problem](x, d) := by
  simpa [CompositeNonsmoothOptimizationProblem.objective,
    CompositeNonsmoothOptimizationProblem.firstOrderModel] using
    compositeNonsmoothStationaryCondition_iff_nonneg_compositeNonsmoothDF
      problem.outerFunction problem.smoothMap x
      problem.smoothMap_contDiff problem.outerFunction_convex

/-- If the objective of a composite nonsmooth problem `problem` is locally Lipschitz at `x`,
then `0 ∈ ∂ problem(x)` is equivalent to nonnegativity of `DF[problem](x, d)` in every
direction. -/
theorem zero_mem_clarkeDifferential_iff_nonneg_firstOrderModel
    (problem : CompositeNonsmoothOptimizationProblem n m) (x : Point)
    [LocallyLipschitzAt problem x] :
    0 ∈ clarkeDifferential problem x ↔
      ∀ d : Point, 0 ≤ DF[problem](x, d) := by
  let _ : LocallyLipschitzAt (problem.outerFunction ∘ problem.smoothMap) x := by
    simpa [CompositeNonsmoothOptimizationProblem.objective] using
      (inferInstance : LocallyLipschitzAt problem x)
  simpa [CompositeNonsmoothOptimizationProblem.objective,
    CompositeNonsmoothOptimizationProblem.firstOrderModel] using
    zero_mem_clarkeDifferential_comp_iff_nonneg_compositeNonsmoothDF
      problem.outerFunction problem.smoothMap x
      problem.smoothMap_contDiff problem.outerFunction_convex

end CompositeNonsmoothOptimizationProblem

#print axioms CompositeNonsmoothOptimizationProblem.firstOrderModel
#print axioms compositeNonsmoothDF

end
