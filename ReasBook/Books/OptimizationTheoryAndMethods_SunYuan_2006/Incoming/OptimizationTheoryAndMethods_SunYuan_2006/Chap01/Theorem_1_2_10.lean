/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Matrix.Rayleigh

-- Theorems on `EuclideanSpace ℂ (Fin n)` compare `Matrix.rayleighQuotient` with
-- `ContinuousLinearMap.rayleighQuotient` via `A.toEuclideanLin.toContinuousLinearMap`
-- and relate the matrix quotient to the extremal eigenvalues.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_10.lean
Theorem 1.2.10 (1) Nonzero complex scaling leaves the matrix Rayleigh quotient unchanged. -/
#check (_root_.Matrix.rayleighQuotient_smul :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : EuclideanSpace ℂ (Fin n)) {α : ℂ} (hα : α ≠ 0),
      Matrix.rayleighQuotient A (α • u) = Matrix.rayleighQuotient A u)

/- (2) The greatest eigenvalue is attained on the unit sphere. -/
#check (_root_.Matrix.isGreatest_unitSphere_rayleighQuotient :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax),
      IsGreatest ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) lambdaMax)

/- (3) The greatest eigenvalue is attained on the nonzero domain. -/
#check (_root_.Matrix.isGreatest_nonzero_rayleighQuotient :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax),
      IsGreatest ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
        ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n)))) lambdaMax)

/- (4) The least eigenvalue is attained on the unit sphere. -/
#check (_root_.Matrix.isLeast_unitSphere_rayleighQuotient :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin),
      IsLeast ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) lambdaMin)

/- (5) The least eigenvalue is attained on the nonzero domain. -/
#check (_root_.Matrix.isLeast_nonzero_rayleighQuotient :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin),
      IsLeast ((fun u : EuclideanSpace ℂ (Fin n) ↦ Complex.re (Matrix.rayleighQuotient A u)) ''
        ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n)))) lambdaMin)

/- (6) The Rayleigh quotient on a nonzero vector lies between the extremal eigenvalues. -/
#check (_root_.Matrix.rayleighQuotient_mem_Icc_eigenvalues :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin lambdaMax : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax)
    (u : EuclideanSpace ℂ (Fin n)) (hu : u ≠ 0),
      Complex.re (Matrix.rayleighQuotient A u) ∈ Set.Icc lambdaMin lambdaMax)

/- (7) The Rayleigh shift minimizes the residual norm among real shifts. -/
#check (_root_.Matrix.rayleighResidual_le_shiftResidual :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)) (μ : ℝ),
      let rq := Complex.re (Matrix.rayleighQuotient A u)
      ‖A.toEuclideanLin u - (rq : ℂ) • u‖ ≤ ‖A.toEuclideanLin u - (μ : ℂ) • u‖)

/- Quadratic-form comparison, eigenbasis evaluation, one-sided bounds, and residual orthogonality. -/
#check (_root_.Matrix.toEuclideanLin_reApplyInnerSelf_eq_dotProduct_mulVec :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)),
      (((A.toEuclideanLin.toContinuousLinearMap).reApplyInnerSelf u : ℂ)) =
        dotProduct (star u.ofLp) (A.mulVec u.ofLp))

#check (_root_.Matrix.rayleighQuotient_eq_ofReal_toEuclideanLin_rayleighQuotient :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)),
      let T := A.toEuclideanLin.toContinuousLinearMap
      Matrix.rayleighQuotient A u = (T.rayleighQuotient u : ℂ))

#check (_root_.Matrix.rayleighQuotient_re_eigenvectorBasis :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (i : Fin n),
      Complex.re (Matrix.rayleighQuotient A (hA.eigenvectorBasis i)) = hA.eigenvalues i)

#check (_root_.Matrix.rayleighQuotient_le_of_isGreatest_eigenvalue :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range hA.eigenvalues) lambdaMax),
      ∀ u : EuclideanSpace ℂ (Fin n), u ≠ 0 → Complex.re (Matrix.rayleighQuotient A u) ≤ lambdaMax)

#check (_root_.Matrix.isLeast_eigenvalue_le_rayleighQuotient :
    ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range hA.eigenvalues) lambdaMin),
      ∀ u : EuclideanSpace ℂ (Fin n), u ≠ 0 → lambdaMin ≤ Complex.re (Matrix.rayleighQuotient A u))

#check (_root_.Matrix.rayleighResidual_inner_eq_zero :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin n)),
      let rq := Complex.re (Matrix.rayleighQuotient A u)
      inner ℂ (A.toEuclideanLin u - (rq : ℂ) • u) u = 0)
