/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Definition_3_8
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap03.Theorem_3_16_1

universe u v

open ContinuousLinearMap
open scoped InnerProductSpace

variable {𝓗 : Type u} {𝓚 : Type v}
variable [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
variable [NormedAddCommGroup 𝓚] [InnerProductSpace ℝ 𝓚] [CompleteSpace 𝓚]

/- Definition 3.26 introduces the affine normal-equation solution set
`C_y = {x | T⋆ (T x) = T⋆ y}`. -/
abbrev moorePenroseSolutionSet (T : 𝓗 →L[ℝ] 𝓚) (y : 𝓚) : Set 𝓗 :=
  {x | adjoint T (T x) = adjoint T y}

/-- Membership in the normal-equation solution set is exactly the equation
`T⋆ (T x) = T⋆ y`. -/
theorem mem_moorePenroseSolutionSet_iff (T : 𝓗 →L[ℝ] 𝓚) (y : 𝓚) (x : 𝓗) :
    x ∈ moorePenroseSolutionSet T y ↔ adjoint T (T x) = adjoint T y := by
  rfl

/-- For a closed-range operator, the normal-equation solution set is a Chebyshev set. -/
theorem isChebyshev_moorePenroseSolutionSet (T : 𝓗 →L[ℝ] 𝓚)
    (hT_closed : IsClosed (T.range : Set 𝓚)) (y : 𝓚) :
    IsChebyshev (moorePenroseSolutionSet T y) := by
  -- The solution set is nonempty, closed, and convex, so Theorem 3.16.1 applies.
  refine isChebyshev_of_nonempty_isClosed_convex ?_ ?_ ?_
  · -- Write the projection of `y` onto the closed range of `T` as `T x`; then `y - T x ∈ ker T†`.
    haveI : CompleteSpace T.range := hT_closed.completeSpace_coe
    obtain ⟨x, hx⟩ := T.range.starProjection_apply_mem y
    have hker : y - T.range.starProjection y ∈ (adjoint T).ker := by
      rw [← orthogonal_range]
      exact T.range.sub_starProjection_mem_orthogonal y
    have hzero : adjoint T (y - T x) = 0 := by
      rw [← hx] at hker
      exact hker
    rw [map_sub, sub_eq_zero] at hzero
    exact ⟨x, hzero.symm⟩
  · exact isClosed_eq ((adjoint T).continuous.comp T.continuous) continuous_const
  · intro x hx z hz a b _ _ hab
    rw [mem_moorePenroseSolutionSet_iff] at hx hz ⊢
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, hx, hz, ← add_smul, hab, one_smul]
