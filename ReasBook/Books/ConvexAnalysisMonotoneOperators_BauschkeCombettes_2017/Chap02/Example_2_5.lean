/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib

open Matrix

/-- The canonical real symmetric matrix space `𝕊^N` is the self-adjoint submodule of real
`N × N` matrices. -/
noncomputable abbrev realSymmetricMatrixSubmodule (N : ℕ) :
    Submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)

/- The source-facing real symmetric matrix space is written `𝕊^N`. -/
notation "𝕊[" N "]" => realSymmetricMatrixSubmodule N

/-- Example 2.5: for a strictly positive integer `N`, the real vector subspace of symmetric
`N × N` matrices is the canonical self-adjoint submodule of `Matrix (Fin N) (Fin N) ℝ`;
equivalently, membership is the library predicate `A.IsSymm`. -/
@[simp] theorem mem_selfAdjoint_submodule_iff_isSymm
    {N : ℕ+} {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ 𝕊[N] ↔ A.IsSymm := by
  change IsSelfAdjoint A ↔ A.IsSymm
  rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose, Matrix.IsSymm, Matrix.conjTranspose,
    show Aᵀ.map star = Aᵀ by ext i j; simp]

/-- Example 2.5 in textbook coordinates: membership in the canonical self-adjoint submodule is the
condition `Aᵀ = A`. -/
theorem mem_selfAdjoint_submodule_iff
    {N : ℕ+} {A : Matrix (Fin N) (Fin N) ℝ} :
    A ∈ 𝕊[N] ↔ Aᵀ = A := by
  rw [mem_selfAdjoint_submodule_iff_isSymm, Matrix.IsSymm]
