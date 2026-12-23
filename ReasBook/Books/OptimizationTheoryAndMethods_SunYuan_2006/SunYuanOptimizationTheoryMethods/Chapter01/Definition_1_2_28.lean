/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Holder
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_21
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_27
import ReasLib.Analysis.Normed.DirectionalContinuity
import ReasLib.Analysis.Calculus.Gateaux.Continuity
import ReasLib.Analysis.Calculus.Gateaux.Counterexample
import ReasLib.Analysis.Calculus.Gateaux.LineDeriv
import ReasLib.Analysis.Calculus.Gateaux.Holder
import ReasLib.Analysis.Calculus.Gateaux.Euclidean
import ReasLib.Analysis.Calculus.Gateaux.Segment
import ReasLib.Analysis.Calculus.Gateaux.Integral
import Mathlib.Tactic.Recall

open Set
open scoped Interval Topology

-- Domain sampling:
-- * core/canonical owners: `HasFDerivAt`, `HasStrictFDerivAt`
-- * chapter bridge/view owner for Gateaux differentiability:
--   `IsGateauxDerivativeWithinAt` / `OpenGateauxDifferentiableWithinAt`
-- * chapter bridge/view owner for linewise within-set continuity:
--   `AlongLineWithinAt`
-- * chapter source-facing owner for Euclidean-valued directional hemicontinuity:
--   `DirectionalHemicontinuousWithinAt`

/-
Canonical recall for the two source definitions from Chapter01 Definition 1.2.28.

Fréchet differentiability at `x` with derivative `A` is formalized by `HasFDerivAt F A x`.
Fréchet differentiability at `x` without a chosen derivative is formalized by
`DifferentiableAt ℝ F x`.
Strong Fréchet differentiability at `x` with derivative `A` is formalized by
`HasStrictFDerivAt F A x`.

The Gateaux bridge owner from the previous item is `OpenGateauxDifferentiableWithinAt`, with primitive
directional-derivative data recorded by `IsGateauxDerivativeWithinAt`.

The linewise continuity owner reused below is `AlongLineWithinAt`; the source-facing Euclidean
specialization from Definition 1.2.21 is `DirectionalHemicontinuousWithinAt`.

The remaining numbered source consequences are recorded below using these existing owners.
-/

#check HasFDerivAt
#check DifferentiableAt
#check HasStrictFDerivAt
#check IsGateauxDerivativeWithinAt
#check OpenGateauxDifferentiableWithinAt
#check DirectionalHemicontinuousWithinAt

section GenericNormed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [NormedAddCommGroup G] [NormedSpace 𝕜 G]

recall _root_.gateauxDifferentiableWithinAt_of_hasFDerivAt {D : Set E} {F : E → G} {A : E →L[𝕜] G} {x : E}
    (hD_open : IsOpen D)
    (hx : x ∈ D)
    (hF : HasFDerivAt F A x) :
    OpenGateauxDifferentiableWithinAt 𝕜 D F x

#check @_root_.gateauxDerivative_eq_fderiv

end GenericNormed

section RealNormed

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

recall _root_.alongLineWithinAt_univ_of_continuousAt (F : E → G) (x : E) (hF : ContinuousAt F x) :
    AlongLineWithinAt ContinuousWithinAt Set.univ F x

recall _root_.alongLineWithinAt_of_gateauxDifferentiableWithinAt {D : Set E} {F : E → G} {x : E}
    (hG : OpenGateauxDifferentiableWithinAt ℝ D F x) :
    AlongLineWithinAt ContinuousWithinAt D F x

/- Chapter01 Definition 1.2.28 (3): Fréchet differentiability at `x` implies continuity
at `x`. -/
#check HasFDerivAt.continuousAt

/- Chapter01 Definition 1.2.28 (4): strong Fréchet differentiability at `x` implies Fréchet
differentiability at `x`. -/
#check HasStrictFDerivAt.hasFDerivAt

/-- Helper for Chapter01 Definition 1.2.28: a point on the affine line through `x` and `y`
can be re-expanded from the base parameter `t` by the displacement `(s - t) • (y - x)`. -/
lemma lineMapApply_eq_baseAdd_smul_sub
    {x y : E} {s t : ℝ} :
    AffineMap.lineMap x y s = AffineMap.lineMap x y t + (s - t) • (y - x) := by
  -- Expand both affine points from the same base point `x` and collect the direction terms.
  have hs : s = t + (s - t) := by ring
  calc
    AffineMap.lineMap x y s = x + s • (y - x) := by
      simp [AffineMap.lineMap_apply_module', add_comm]
    _ = x + (t + (s - t)) • (y - x) := by
      exact congrArg (fun r : E ↦ x + r) (congrArg (fun r : ℝ ↦ r • (y - x)) hs)
    _ = x + (t • (y - x) + (s - t) • (y - x)) := by rw [add_smul]
    _ = (x + t • (y - x)) + (s - t) • (y - x) := by rw [add_assoc]
    _ = AffineMap.lineMap x y t + (s - t) • (y - x) := by
      simp [AffineMap.lineMap_apply_module', add_comm]

#check @_root_.segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt

#check @_root_.isGateauxDerivativeWithinAt_sub_clm

#check @_root_.isGateauxDerivativeWithinAt_comp_clm

/-- Helper for Chapter01 Definition 1.2.28: a segment-wise operator norm bound on the Gateaux
derivative yields the standard mean-value estimate for `F y - F x`. -/
lemma segmentNormBoundOfGateauxDerivative
    {D : Set E} {F : E → G} {F' : E → E →L[ℝ] G}
    {x y : E} {C : ℝ}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hx : x ∈ D)
    (hy : y ∈ D)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' (AffineMap.lineMap x y t)‖ ≤ C) :
    ‖F y - F x‖ ≤ C * ‖y - x‖ := by
  -- Apply the one-variable mean-value inequality to the segment pullback of `F`.
  set g : ℝ → G := fun t ↦ F (AffineMap.lineMap x y t)
  have hderiv :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (F' (AffineMap.lineMap x y t) (y - x)) (Set.Icc (0 : ℝ) 1) t := by
    simpa [g] using
      segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt hD_convex hGateaux hx hy
  have hbound' :
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖F' (AffineMap.lineMap x y t) (y - x)‖ ≤ C * ‖y - x‖ := by
    intro t ht
    calc
      ‖F' (AffineMap.lineMap x y t) (y - x)‖ ≤ ‖F' (AffineMap.lineMap x y t)‖ * ‖y - x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y - x‖ := by
        gcongr
        exact hbound t (Set.Ico_subset_Icc_self ht)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) hderiv hbound'
  simpa [g] using hseg

/-- Helper for Chapter01 Definition 1.2.28: a segment-wise bound on
`‖F' - F' x‖` controls the linearization remainder along that segment. -/
lemma segmentLinearizationDeviationBound
    {D : Set E} {F : E → G} {F' : E → E →L[ℝ] G}
    {x y z : E} {C : ℝ}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ w ∈ D, IsGateauxDerivativeWithinAt ℝ D F w (F' w))
    (hy : y ∈ D)
    (hz : z ∈ D)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' (AffineMap.lineMap z y t) - F' x‖ ≤ C) :
    ‖F y - F z - F' x (y - z)‖ ≤ C * ‖y - z‖ := by
  -- Apply the segment norm bound to the shifted map `w ↦ F w - F' x w`.
  have hshifted :
      ‖(F y - F' x y) - (F z - F' x z)‖ ≤ C * ‖y - z‖ := by
    exact
      segmentNormBoundOfGateauxDerivative
        (D := D)
        (F := fun w ↦ F w - F' x w)
        (F' := fun w ↦ F' w - F' x)
        hD_convex
        (fun w hw ↦ isGateauxDerivativeWithinAt_sub_clm (A := F' x) (hGateaux w hw))
        hz
        hy
        hbound
  have hremainder :
      (F y - F' x y) - (F z - F' x z) = F y - F z - F' x (y - z) := by
    rw [map_sub]
    abel
  -- Rewrite the shifted-map difference into the usual first-order remainder.
  calc
    ‖F y - F z - F' x (y - z)‖ = ‖(F y - F' x y) - (F z - F' x z)‖ := by
      rw [hremainder]
    _ ≤ C * ‖y - z‖ := hshifted

recall _root_.alongLineWithinAt_of_continuousOn {D : Set E} {F : E → G} {x : E}
    (hx : x ∈ D)
    (hcont : ContinuousOn F D) :
    AlongLineWithinAt ContinuousWithinAt D F x

#check @_root_.segmentIntegrandContinuousOn_of_alongLine

#check @_root_.hasFDerivAt_of_gateauxDerivative_continuousOn

#check @_root_.norm_image_sub_le_of_segment_fderiv_bound

#check @_root_.norm_image_sub_sub_le_of_segment_fderiv_deviation_bound

#check @_root_.segmentIntegral_eq_sub

#check @_root_.holderRemainderBound

end RealNormed

section Euclidean

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Target" => EuclideanSpace ℝ (Fin m)

#check @_root_.gateauxNotFrechetCounterexampleScalar

#check @_root_.gateauxCounterexampleScalar_hasDerivAt_zeroAlongLine

#check @_root_.gateauxCounterexampleCubicPath

#check @_root_.gateauxCounterexampleScalar_path_eq_half

recall _root_.exists_gateauxDifferentiableAt_not_hasFDerivAt :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1),
      OpenGateauxDifferentiableWithinAt ℝ Set.univ F 0 ∧
      ¬ DifferentiableAt ℝ F 0

#check @_root_.jacobianMatrix_eq_gateauxDerivativeMatrix

#check @_root_.meanValue_exists_component_parameters

end Euclidean
