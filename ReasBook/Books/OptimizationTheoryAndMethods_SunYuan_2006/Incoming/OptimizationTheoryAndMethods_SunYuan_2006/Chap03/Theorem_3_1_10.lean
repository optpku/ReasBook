/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import Mathlib.Analysis.Matrix.PosDef
import ReasLib.LinearAlgebra.Matrix.PosDef.SpectralForms
import ReasLib.LinearAlgebra.Matrix.PosDef.Kantorovich

open Matrix
open scoped Matrix BigOperators

/- The inverse is diagonal in the original orthonormal eigenbasis, with reciprocal eigenvalues. -/
#check (_root_.Matrix.PosDef.star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef),
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    (star (U : Matrix (Fin n) (Fin n) ℝ)) * G⁻¹ * (U : Matrix (Fin n) (Fin n) ℝ) =
      diagonal (fun i => (posDefEigenvalues G hG i)⁻¹))

/- The three quadratic forms are weighted sums in the same eigenbasis. -/
#check (_root_.Matrix.PosDef.quadratic_forms_in_eigenbasis :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (x : Fin n → ℝ),
    let U : Matrix.unitaryGroup (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
    let y : Fin n → ℝ := (star (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x
    x ⬝ᵥ x = ∑ i, (y i)^2 ∧
      x ⬝ᵥ (G *ᵥ x) = ∑ i, posDefEigenvalues G hG i * (y i)^2 ∧
      x ⬝ᵥ (G⁻¹ *ᵥ x) = ∑ i, (posDefEigenvalues G hG i)⁻¹ * (y i)^2)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_1_10.lean
Chapter03 Theorem 3.1.10 (Kantorovich inequality): if `G` is a real positive definite
matrix, then for every nonzero vector `x` the quotient
`(xᵀ x)^2 / ((xᵀ G x) * (xᵀ G⁻¹ x))` is bounded below by the expression formed from
the largest and smallest eigenvalues of `G`. -/
#check (_root_.Matrix.PosDef.kantorovich_inequality :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (lambdaMax lambdaMin : ℝ),
    IsGreatest (Set.range (posDefEigenvalues G hG)) lambdaMax →
    IsLeast (Set.range (posDefEigenvalues G hG)) lambdaMin →
    ∀ (x : Fin n → ℝ), x ≠ 0 →
    (x ⬝ᵥ x) ^ (2 : ℕ) /
        ((x ⬝ᵥ (G *ᵥ x)) * (x ⬝ᵥ (G⁻¹ *ᵥ x))) ≥
      ((4 : ℝ) * lambdaMax * lambdaMin) / (lambdaMax + lambdaMin) ^ (2 : ℕ))
