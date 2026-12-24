/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Fact_6_14
import Mathlib.Analysis.InnerProductSpace.ProdL2
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Definition_2_54
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_4
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Proposition_6_21
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap06.Definition_6_9
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap09.Definition_9_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap11.Definition_11_3
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Corollary_12_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Definition_16_1
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_6
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_31
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap27.Proposition_27_5
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap19.Corollary_19_23
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap27.Proposition_27_14

noncomputable section

open scoped BigOperators InnerProductSpace Pointwise

universe u v

namespace ERealFunction

section EqualityConstraints

variable {H : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m : ℕ}

local notation "EqualitySpace" => EuclideanSpace ℝ (Fin m)

/-- The textbook coordinate constraint set is the linear fiber of `equalityCoordinateMap`. -/
theorem coordinateEqualityConstraintSet_eq_preimage_singleton
    (u : Fin m → H) (ρ : EqualitySpace) :
    ({x : H | ∀ i : Fin m, ⟪x, u i⟫_ℝ = ρ i} : Set H) =
      equalityCoordinateMap u ⁻¹' ({ρ} : Set EqualitySpace) := by
  ext x
  simp [equalityCoordinateMap_eq_iff]

variable [CompleteSpace H]

omit [CompleteSpace H] in
/-- Helper for Corollary 27.15: the coordinate image of the effective domain of a `Γ₀`
function is convex because `equalityCoordinateMap` is linear. -/
theorem convex_coordinateImage_effectiveDomain
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    (u : Fin m → H) :
    Convex ℝ (equalityCoordinateMap u '' effectiveDomain f) := by
  -- The effective domain is convex, and linear images preserve convexity.
  simpa using hf.2.convex_effectiveDomain.linear_image (equalityCoordinateMap u).toLinearMap

/-- Pairing `x` with the adjoint multiplier from `equalityCoordinateMap` gives the explicit finite
sum `∑ i, vbar i * ⟪x, u_i⟫`. -/
theorem inner_adjoint_equalityCoordinateMap
    (u : Fin m → H) (x : H) (vbar : EqualitySpace) :
    ⟪x, (equalityCoordinateMap u).adjoint vbar⟫_ℝ =
      ∑ i : Fin m, vbar i * ⟪x, u i⟫_ℝ := by
  calc
    ⟪x, (equalityCoordinateMap u).adjoint vbar⟫_ℝ = ⟪equalityCoordinateMap u x, vbar⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ∑ i : Fin m, vbar i * ⟪x, u i⟫_ℝ := inner_equalityCoordinateMap u x vbar

omit [CompleteSpace H] in
/-- Helper for Corollary 27.15: on the finite-dimensional coordinate codomain, the relative
interior assumption from the source is exactly the strong relative interior input required by
Proposition 27.14. -/
theorem mem_strongRelativeInterior_coordinateImage_of_mem_relativeInterior
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {u : Fin m → H} {ρ : EqualitySpace}
    (hri : ρ ∈ Set.relativeInterior (equalityCoordinateMap u '' effectiveDomain f)) :
    ρ ∈ Set.strongRelativeInterior (equalityCoordinateMap u '' effectiveDomain f) := by
  rw [strongRelativeInterior_eq_relativeInterior_of_finiteDimensional
    (C := equalityCoordinateMap u '' effectiveDomain f)
    (convex_coordinateImage_effectiveDomain hf u)]
  exact hri

/-- Corollary 27.15 (1): the coordinate-equality specialization of Proposition 27.14. The source
assumes a positive number of constraints, but that positivity hypothesis is redundant for the
canonical linear-fiber statement. -/
theorem mem_argmin_coordinate_equality_constraints_iff_exists_neg_sum_smul_mem_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {u : Fin m → H} {ρ : EqualitySpace}
    (hri : ρ ∈ Set.relativeInterior (equalityCoordinateMap u '' effectiveDomain f))
    {xbar : H} :
    xbar ∈ Argmin[({x : H | ∀ i : Fin m, ⟪x, u i⟫_ℝ = ρ i} : Set H)] f.asEReal ↔
      (∀ i : Fin m, ⟪xbar, u i⟫_ℝ = ρ i) ∧
        ∃ vbar : EqualitySpace, -∑ i : Fin m, vbar i • u i ∈ (∂ f) xbar := by
  -- Convert the source-side relative interior hypothesis to Proposition 27.14's `sri` input.
  have hsri :
      ρ ∈ Set.strongRelativeInterior (equalityCoordinateMap u '' effectiveDomain f) :=
    mem_strongRelativeInterior_coordinateImage_of_mem_relativeInterior hf hri
  -- Specialize Proposition 27.14 directly and normalize only the owner API.
  simpa [coordinateEqualityConstraintSet_eq_preimage_singleton, equalityCoordinateMap_eq_iff,
    equalityCoordinateMap_adjoint_apply] using
    (mem_argminOn_linear_fiber_iff_exists_neg_adjoint_mem_subdifferential
      hf (equalityCoordinateMap u) hsri)

/-- Corollary 27.15 (2): every multiplier vector `vbar` satisfying the coordinate subgradient
condition from clause `(1)` makes `xbar` a minimizer of the affine objective
`x ↦ f x + ∑ i, vbar i * ⟪x, u_i⟫`. The feasibility data from clause `(1)` and the target value
`ρ` are redundant for this affine-tilt conclusion, so they are omitted. -/
theorem mem_argmin_coordinate_affine_objective_of_neg_sum_smul_mem_subdifferential
    {f : H → Set.Ioi (⊥ : EReal)} {u : Fin m → H} {xbar : H} {vbar : EqualitySpace}
    (hsub : -∑ i : Fin m, vbar i • u i ∈ (∂ f) xbar) :
    xbar ∈ Argmin
      (fun x : H ↦
        (f x : EReal) + (((∑ i : Fin m, vbar i * ⟪x, u i⟫_ℝ) : ℝ) : EReal)) := by
  have hsub' : -(equalityCoordinateMap u).adjoint vbar ∈ (∂ f) xbar := by
    simpa [equalityCoordinateMap_adjoint_apply] using hsub
  have harg :
      xbar ∈ Argmin
        (fun x : H ↦
          (f x : EReal) + (⟪x, (equalityCoordinateMap u).adjoint vbar⟫_ℝ : EReal)) := by
    exact mem_argmin_affineObjective_of_neg_mem_subdifferential hsub'
  simpa [inner_adjoint_equalityCoordinateMap] using harg

/-- Corollary 27.15 (3): if `f` is Gâteaux differentiable at `xbar`, then the multiplier
condition from clause `(1)` is equivalently the explicit gradient identity
`gradf = -∑ i, vbar i • u i`. As in clause `(1)`, the positivity hypothesis on the number of
constraints is redundant and omitted. -/
theorem
    mem_argmin_coordinate_equality_constraints_iff_exists_eq_neg_sum_smul_of_hasGateauxDerivativeAt
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H))
    {u : Fin m → H} {ρ : EqualitySpace}
    (hri : ρ ∈ Set.relativeInterior (equalityCoordinateMap u '' effectiveDomain f))
    {xbar gradf : H} (hxbar : xbar ∈ effectiveDomain f)
    (hgrad :
      HasGateauxDerivativeAt
        (fun x : H ↦ (f x : EReal).toReal)
        (InnerProductSpace.toDualMap ℝ H gradf) xbar) :
    xbar ∈ Argmin[({x : H | ∀ i : Fin m, ⟪x, u i⟫_ℝ = ρ i} : Set H)] f.asEReal ↔
      (∀ i : Fin m, ⟪xbar, u i⟫_ℝ = ρ i) ∧
        ∃ vbar : EqualitySpace, gradf = -∑ i : Fin m, vbar i • u i := by
  -- Reuse the same finite-dimensional `ri -> sri` bridge as in clause `(1)`.
  have hsri :
      ρ ∈ Set.strongRelativeInterior (equalityCoordinateMap u '' effectiveDomain f) :=
    mem_strongRelativeInterior_coordinateImage_of_mem_relativeInterior hf hri
  -- Reuse the differentiable Proposition 27.14 clause instead of rebuilding it.
  simpa [coordinateEqualityConstraintSet_eq_preimage_singleton, equalityCoordinateMap_eq_iff,
    equalityCoordinateMap_adjoint_apply] using
    (mem_argminOn_linear_fiber_iff_exists_eq_neg_adjoint_of_hasGateauxDerivativeAt
      hf (equalityCoordinateMap u) hsri hxbar hgrad)

end EqualityConstraints

end ERealFunction
