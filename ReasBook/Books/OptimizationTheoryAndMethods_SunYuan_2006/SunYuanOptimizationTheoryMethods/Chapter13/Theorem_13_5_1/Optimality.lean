/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1.Subproblem

open Matrix

noncomputable section

public section

variable {m n : ℕ}

/-- The shifted matrix `H(λ, μ) = B + λ I + μ A Aᵀ` from `(13.5.14)`. -/
def cdtShiftedHessian
    (B : MatrixN n) (A : JacobianMatrix n m) (lambdaStar muStar : ℝ) : MatrixN n :=
  B + lambdaStar • (1 : MatrixN n) + muStar • (A * A.transpose)

/-- The matrix `H(λ, μ) = B + λ I + μ A Aᵀ` is symmetric whenever `B` is symmetric. -/
theorem cdtShiftedHessian_isSymm
    {B : MatrixN n} (hB : B.IsSymm) (A : JacobianMatrix n m) (lambdaStar muStar : ℝ) :
    (cdtShiftedHessian B A lambdaStar muStar).IsSymm := by
  have hI : (1 : MatrixN n).IsSymm := Matrix.isSymm_one
  have hAAT : (A * A.transpose).IsSymm := by
    change (A * A.transpose)ᵀ = A * A.transpose
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  simpa [cdtShiftedHessian, add_assoc] using
    (hB.add (hI.smul lambdaStar)).add (hAAT.smul muStar)

/-- The matrix `H(λ, μ) = B + λ I + μ A Aᵀ` is Hermitian over `ℝ` whenever `B` is symmetric. -/
theorem cdtShiftedHessian_isHermitian
    {B : MatrixN n} (hB : B.IsSymm) (A : JacobianMatrix n m) (lambdaStar muStar : ℝ) :
    (cdtShiftedHessian B A lambdaStar muStar).IsHermitian :=
  (Matrix.isHermitian_iff_isSymm).2 (cdtShiftedHessian_isSymm hB A lambdaStar muStar)

/-- An optimality pair `(λ, μ)` for a CDT solution `dStar` satisfies the source nonnegativity,
stationarity, and complementarity conditions `(13.5.11)`-`(13.5.13)`. -/
class IsCdtOptimalityPair
    (B : MatrixN n) (g : StepVector n) (A : JacobianMatrix n m) (c : ConstraintVector m)
    (Δ ξ : ℝ) (dStar : StepVector n) (lambdaStar muStar : ℝ) : Prop where
  lambda_nonneg : 0 ≤ lambdaStar
  mu_nonneg : 0 ≤ muStar
  stationarity :
    Matrix.toEuclideanLin (cdtShiftedHessian B A lambdaStar muStar) dStar =
      -(g + muStar • Matrix.toEuclideanLin A c)
  trustRegionComplementarity : lambdaStar * (Δ - ‖dStar‖) = 0
  residualComplementarity :
    muStar * (ξ - ‖cdtConstraintResidual c A dStar‖) = 0

namespace Matrix

/-- A real square matrix has at most one negative eigenvalue when it is Hermitian and no two
distinct ordered Hermitian eigenvalue indices carry negative values. -/
def HasAtMostOneNegativeEigenvalue (H : MatrixN n) : Prop :=
  ∃ hH : H.IsHermitian,
    ∀ i j : Fin n, i ≠ j →
      ¬ (hH.eigenvalues i < 0 ∧ hH.eigenvalues j < 0)

/-- Bridge/view expansion of `H.HasAtMostOneNegativeEigenvalue` along a chosen Hermitian witness. -/
theorem hasAtMostOneNegativeEigenvalue_iff
    {H : MatrixN n} (hH : H.IsHermitian) :
    H.HasAtMostOneNegativeEigenvalue ↔
      ∀ i j : Fin n, i ≠ j → ¬ (hH.eigenvalues i < 0 ∧ hH.eigenvalues j < 0) := by
  constructor
  · intro hAtMostOne i j hij
    rcases hAtMostOne with ⟨hH', hAtMostOne⟩
    have hh : hH' = hH := Subsingleton.elim _ _
    subst hh
    exact hAtMostOne i j hij
  · intro hAtMostOne
    exact ⟨hH, hAtMostOne⟩

end Matrix
