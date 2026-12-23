/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.LinearAlgebra.Matrix.ConjugateFamily

-- Domain sampling for this item:
-- * source-facing owner: `Matrix.IsConjugateFamily`
-- * core/canonical owners: `LinearMap.BilinForm.iIsOrtho`, `Matrix.toBilin'`
-- * downstream positive-definite consequence: `LinearMap.BilinForm.linearIndependent_of_iIsOrtho`

namespace Matrix

variable {m n : ℕ}

#check @_root_.Matrix.IsConjugateFamily

#check @_root_.Matrix.isConjugateFamily_iff

/-- Helper for Chapter04 Definition 4.1.1: a positive definite matrix gives each conjugate
direction a nonzero self-pairing under `G.toBilin'`. -/
lemma conjugateSelf_not_isOrtho_of_posDef {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {d : Fin m → Fin n → ℝ} (hd : G.IsConjugateFamily d) :
    ∀ i, ¬ G.toBilin'.IsOrtho (d i) (d i) := by
  intro i hSelfOrtho
  -- Positive definiteness yields strict positivity of the quadratic value on each nonzero vector.
  have hPos : 0 < dotProduct (d i) (G *ᵥ d i) := by
    simpa using hG.dotProduct_mulVec_pos (hd.nonzero i)
  -- Orthogonality to itself would force that same quantity to vanish.
  have hZero : dotProduct (d i) (G *ᵥ d i) = 0 := by
    simpa [LinearMap.BilinForm.isOrtho_def, Matrix.toBilin'_apply'] using hSelfOrtho
  exact (ne_of_gt hPos) hZero

#check @_root_.Matrix.linearIndependent_of_isConjugateFamily

#check @_root_.Matrix.isConjugateFamily_one_iff

end Matrix
