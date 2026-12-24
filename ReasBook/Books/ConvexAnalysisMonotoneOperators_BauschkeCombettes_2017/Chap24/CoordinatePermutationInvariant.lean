/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Permutation

universe u

/-- The coordinate permutation induced by `σ` on the canonical Euclidean model
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable abbrev permuteCoordVec {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm (((EuclideanSpace.equiv (Fin N) ℝ) x) ∘ σ.symm)

/-- `permuteCoordVec σ` is multiplication by the permutation matrix of `σ.symm`. The inverse is
needed because `σ.permMatrix ℝ` sends `x` to `x ∘ σ`, while `permuteCoordVec σ` sends `x` to
`x ∘ σ.symm`. -/
theorem permuteCoordVec_eq_mulVec
    {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)) :
    (permuteCoordVec σ x : Fin N → ℝ) =
      Matrix.mulVec (Equiv.Perm.permMatrix ℝ σ.symm)
        ((EuclideanSpace.equiv (Fin N) ℝ) x) := by
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- A function on `EuclideanSpace ℝ (Fin N)` is symmetric when it is invariant under coordinate
permutations. -/
def CoordinatePermutationInvariant {N : ℕ} {α : Type u}
    (φ : EuclideanSpace ℝ (Fin N) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (x : EuclideanSpace ℝ (Fin N)),
    φ (permuteCoordVec σ x) = φ x

/-- Coordinate-permutation invariance can be applied to a chosen coordinate permutation. -/
theorem CoordinatePermutationInvariant.comp_perm_eq
    {N : ℕ} {α : Type u} {φ : EuclideanSpace ℝ (Fin N) → α}
    (hφ : CoordinatePermutationInvariant φ) (σ : Equiv.Perm (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) :
    φ (permuteCoordVec σ x) = φ x :=
  hφ σ x
