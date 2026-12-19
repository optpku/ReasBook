/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

import Mathlib
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import ReasLib.Analysis.Calculus.LineDeriv.FDeriv

open scoped Gradient InnerProductSpace

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

#check (_root_.ContinuousLinearMap.quadraticAffine : (H →L[ℝ] H) → H → H → ℝ)

#check (_root_.ContinuousLinearMap.quadraticAffine_apply :
  ∀ (L : H →L[ℝ] H) (u y : H), L.quadraticAffine u y = ⟪L y, y⟫_ℝ - ⟪y, u⟫_ℝ)

#check (_root_.ContinuousLinearMap.quadraticAffine_contDiff_two :
  ∀ (L : H →L[ℝ] H) (u : H), ContDiff ℝ 2 (L.quadraticAffine u))

section

variable [CompleteSpace H]

/- ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017:Chap02/Example_2_57.lean
The Fréchet derivative of the quadratic-affine functional is represented by the
symmetrized operator applied at the base point, minus the affine vector. -/
#check (_root_.ContinuousLinearMap.quadraticAffine_hasFDerivAt :
  ∀ (L : H →L[ℝ] H) (u x : H),
    HasFDerivAt (L.quadraticAffine u) (InnerProductSpace.toDual ℝ H ((L + L.adjoint) x - u)) x)

#check (_root_.ContinuousLinearMap.quadraticAffine_hasGradientAt :
  ∀ (L : H →L[ℝ] H) (u x : H),
    HasGradientAt (L.quadraticAffine u) ((L + L.adjoint) x - u) x)

#check (_root_.ContinuousLinearMap.gradient_quadraticAffine :
  ∀ (L : H →L[ℝ] H) (u : H), ∇ (L.quadraticAffine u) = fun x ↦ (L + L.adjoint) x - u)

#check (_root_.ContinuousLinearMap.hasFDerivAt_gradient_quadraticAffine :
  ∀ (L : H →L[ℝ] H) (u x : H), HasFDerivAt (∇ (L.quadraticAffine u)) (L + L.adjoint) x)

#check (_root_.ContinuousLinearMap.fderiv_gradient_quadraticAffine :
  ∀ (L : H →L[ℝ] H) (u x : H), fderiv ℝ (∇ (L.quadraticAffine u)) x = L + L.adjoint)

end
