/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.DiagonalDominance

open scoped BigOperators

-- Semantic recall: `eigenvalue_mem_ball` in
-- `Mathlib.LinearAlgebra.Matrix.Gershgorin` is the canonical Gershgorin API for clause (1).
-- Semantic recall: `Matrix.IsHermitian.eigenvalues` is the source-facing owner for Hermitian
-- spectral statements in this chapter. The real matrix spectrum and `A.mulVecLin` spectrum are
-- companion bridge views, related by `hA.spectrum_real_eq_range_eigenvalues`.

/- Chapter01 Theorem 1.2.14 (1): every eigenvalue of a complex square matrix lies in one of its
Gershgorin disks. This is exactly `eigenvalue_mem_ball`. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_14.lean
Gershgorin's closed-disk enclosure. -/
#check (@_root_.eigenvalue_mem_ball :
  ∀ {K n : Type*} [NormedField K] [Fintype n] [DecidableEq n] {A : Matrix n n K}
    {μ : K} (_ : Module.End.HasEigenvalue A.toLin' μ),
    ∃ k, μ ∈ Metric.closedBall (A k k) (∑ j ∈ Finset.univ.erase k, ‖A k j‖))

#check (@_root_.Matrix.gershgorinLowerBound :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n], Matrix n n 𝕜 → ℝ)

#check (@_root_.Matrix.gershgorinUpperBound :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n], Matrix n n 𝕜 → ℝ)

#check (@_root_.RCLike.bounds_of_real_mem_closedBall :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} {x r : ℝ},
    (x : 𝕜) ∈ Metric.closedBall z r → RCLike.re z - r ≤ x ∧ x ≤ RCLike.re z + r)

#check (@_root_.Matrix.spectrum_real_mulVecLin :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜),
    spectrum ℝ A.mulVecLin = spectrum ℝ A)

/- Chapter01 Theorem 1.2.14 (2): every indexed Hermitian eigenvalue is bounded below by the lower
Gershgorin interval endpoint. -/
#check (@_root_.Matrix.gershgorinLowerBound_le_eigenvalue :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian) (i : n),
    A.gershgorinLowerBound ≤ hA.eigenvalues i)

#check (@_root_.Matrix.gershgorinLowerBound_le_sInf_eigenvalues :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian),
    A.gershgorinLowerBound ≤ sInf (Set.range hA.eigenvalues))

#check (@_root_.Matrix.gershgorinLowerBound_le_sInf_spectrum_real :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (_ : A.IsHermitian),
    A.gershgorinLowerBound ≤ sInf (spectrum ℝ A))

#check (@_root_.Matrix.gershgorinLowerBound_le_sInf_spectrum_mulVecLin :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (A : Matrix n n 𝕜) (_ : A.IsHermitian),
    A.gershgorinLowerBound ≤ sInf (spectrum ℝ A.mulVecLin))

/- Chapter01 Theorem 1.2.14 (3): every indexed Hermitian eigenvalue is bounded above by the upper
Gershgorin interval endpoint. -/
#check (@_root_.Matrix.eigenvalue_le_gershgorinUpperBound :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian) (i : n),
    hA.eigenvalues i ≤ A.gershgorinUpperBound)

#check (@_root_.Matrix.sSup_eigenvalues_le_gershgorinUpperBound :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian),
    sSup (Set.range hA.eigenvalues) ≤ A.gershgorinUpperBound)

#check (@_root_.Matrix.sSup_spectrum_real_le_gershgorinUpperBound :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (_ : A.IsHermitian),
    sSup (spectrum ℝ A) ≤ A.gershgorinUpperBound)

#check (@_root_.Matrix.sSup_spectrum_mulVecLin_le_gershgorinUpperBound :
  ∀ {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n]
    (A : Matrix n n 𝕜) (_ : A.IsHermitian),
    sSup (spectrum ℝ A.mulVecLin) ≤ A.gershgorinUpperBound)
