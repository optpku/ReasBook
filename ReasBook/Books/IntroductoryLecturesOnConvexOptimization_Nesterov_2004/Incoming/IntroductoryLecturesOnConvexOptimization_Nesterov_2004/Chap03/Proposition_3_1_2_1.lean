/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_8
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_1_1_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_12
import ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped BigOperators WithTopConvexAnalysis

universe u v

variable {X : Type u} {ι : Type*} [Fintype ι]
  [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]

/- Proposition 3.1.2.1 lies in the chapter's closed-convex weighted pointwise-supremum domain.

Primary domain:
- weighted pointwise suprema of `WithTop ℝ`-valued functions on a real topological module.

Sampled owner-style declarations:
- `pointwiseSupremumOn` and `pointwiseSupremumOn_apply`
- `pointwiseSupremumOnEffectiveDomain`
- `ClosedConvexOn.pointwise_sSup`
- `ClosedConvexOn.nonneg_smul` and `ClosedConvexOn.add_inter`

Best owner abstraction:
- source-facing: this proposition checks the weighted pointwise supremum theorem and records
  the admissible weighted-slice, slice bound, and effective-epigraph specializations
- core/canonical: `pointwiseSupremumOn`, `ClosedConvexFunction.finset_nonneg_weighted_sum`,
  and `ClosedConvexFunction.pointwise_sSup`
- bridge/view: the weighted slice family
  `fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x`

Primitive data:
- a weight set `Δ : Set (ι → ℝ)`
- a family `f : ι → X → WithTop ℝ`
- nonemptiness of `Δ`
- coordinatewise nonnegativity of the weights in `Δ`
- closed-convexity of each component `f i`

Derived API:
- the weighted-slice pointwise-supremum owner
  `pointwiseSupremumOn Δ (fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x)`
- `ClosedConvexFunction.pointwise_sSup_nonneg_weighted` for the closed convexity of this supremum

The componentwise assumptions and the nonnegative weights give the slice closed-convexity
required by `ClosedConvexFunction.pointwise_sSup`. Proposition 3.9 uses the same weighted theorem. -/

-- Proof sketch: first prove each weighted slice is a closed convex function by finite induction on
-- the sum, using the nonnegative weighted-add rule at each step. Then identify the effective
-- epigraph of the pointwise supremum with the intersection of the slice effective epigraphs. The
-- closedness and convexity fields of `ClosedConvexFunction` then follow from intersection
-- stability.
/-- Helper for Proposition 3.1.2.1: every admissible nonnegative weighted slice is a closed convex
function. -/
lemma closedConvexFunction_weighted_slice
    {Δ : Set (ι → ℝ)} {f : ι → X → WithTop ℝ}
    (hΔ_nonneg : ∀ ⦃weights⦄, weights ∈ Δ → ∀ i, 0 ≤ weights i)
    (hf : ∀ i, ClosedConvexFunction (f i))
    {weights : ι → ℝ} (hs : weights ∈ Δ) :
    ClosedConvexFunction (fun x ↦ ∑ i, (weights i : WithTop ℝ) * f i x) := by
  exact ClosedConvexFunction.finset_nonneg_weighted_sum Finset.univ
    (fun i _ ↦ hΔ_nonneg hs i) (fun i _ ↦ hf i)

/-- Helper for Proposition 3.1.2.1: each admissible weighted slice lies below the pointwise
supremum. -/
lemma weighted_slice_le_pointwiseSupremumOn
    {Δ : Set (ι → ℝ)} {f : ι → X → WithTop ℝ}
    {weights : ι → ℝ} (hs : weights ∈ Δ) (x : X) :
    (∑ i, (weights i : WithTop ℝ) * f i x) ≤
      pointwiseSupremumOn Δ (fun y weights ↦ ∑ i, (weights i : WithTop ℝ) * f i y) x := by
  exact ClosedConvexOn.slice_le_pointwiseSupremumOn
    (φ := fun y weights ↦ ∑ i, (weights i : WithTop ℝ) * f i y) (x := x) hs

-- The legacy imports make definitional comparison of the weighted epigraph expressions costly.
set_option maxHeartbeats 800000 in
/-- Helper for Proposition 3.1.2.1: the effective epigraph of the weighted pointwise supremum is
the intersection of the slice effective epigraphs. -/
lemma effectiveEpigraph_pointwiseSupremumOn_nonneg_weighted_eq_iInter
    {Δ : Set (ι → ℝ)} {f : ι → X → WithTop ℝ}
    (hΔ_nonempty : Δ.Nonempty) :
    WithTopConvexAnalysis.effectiveEpigraph
        (pointwiseSupremumOn Δ (fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x)) =
      ⋂ weights : Δ,
        WithTopConvexAnalysis.effectiveEpigraph
          (fun x ↦ ∑ i, ((weights.1 i : ℝ) : WithTop ℝ) * f i x) := by
  exact WithTopConvexAnalysis.effectiveEpigraph_pointwiseSupremumOn_eq_iInter
    (X := X) (Δ := Δ) (φ := fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x) hΔ_nonempty

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_1_2_1.lean
Proposition 3.1.2.1: for a nonempty family of coordinatewise nonnegative finite weights, the
weighted pointwise supremum built from the finite sums `x ↦ ∑ i, weights i * f i x` of closed
convex functions is again a closed convex function. -/
#check (_root_.ClosedConvexFunction.pointwise_sSup_nonneg_weighted :
  ∀ {X : Type u} {ι : Type v} [Fintype ι] [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Δ : Set (ι → ℝ)} {f : ι → X → WithTop ℝ},
    Δ.Nonempty →
    (∀ ⦃weights⦄, weights ∈ Δ → ∀ i, 0 ≤ weights i) →
    (∀ i, ClosedConvexFunction (f i)) →
    ClosedConvexFunction
      (pointwiseSupremumOn Δ (fun x weights ↦ ∑ i, (weights i : WithTop ℝ) * f i x)))

end
