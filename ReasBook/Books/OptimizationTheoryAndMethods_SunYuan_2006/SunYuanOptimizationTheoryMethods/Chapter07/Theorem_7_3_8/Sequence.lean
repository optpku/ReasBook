/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Matrix.Spectrum
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_7.Sequence

noncomputable section

open Matrix

section Chapter07Theorem738

variable {m n : ℕ}

section

variable {r : Point n → Residual m} {x : ℕ → Point n} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
variable {xStar : Point n}

/-- The identity-scaled Armijo Levenberg-Marquardt run owner used in Theorem 7.3.8 is the
canonical scaled owner specialized to the nonlinear least-squares objective, its gradient and
Jacobian, and the identity damping matrix. In particular, its stored `update_eq` field ties the
accepted step length `α_k` to the actual iterate update
`x (k + 1) = x k + α k • levenbergMarquardtDirection r (μ k) (x k)`. -/
abbrev IsLevenbergMarquardtArmijoSequence
    (r : Point n → Residual m) (x : ℕ → Point n) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ) :=
  IsScaledLevenbergMarquardtArmijoSequence
    (nonlinearLeastSquaresObjective r)
    (leastSquaresGradient r)
    (residualJacobianMatrix r)
    r
    (fun _ : Point n ↦ (1 : MatrixN n))
    x μ α mIndex

/-- The source rate ratio `τ = M / l` at `xStar`, expressed directly through the Chapter 7
Hermitian-eigenvalue owners for the correction matrix and the Gauss-Newton normal matrix. -/
def levenbergMarquardtLocalRateRatio
    (r : Point n → Residual m) (xStar : Point n) (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm) : ℝ :=
  max
      |((isHermitian_iff_isSymm).2 hCorrectionSymm).eigenvalues₀ ⟨0, by simpa using hn⟩|
      |((isHermitian_iff_isSymm).2 hCorrectionSymm).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| /
    (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
      ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩

/-- Unfolding formula for `levenbergMarquardtLocalRateRatio`. -/
theorem levenbergMarquardtLocalRateRatio_eq
    (r : Point n → Residual m) (xStar : Point n) (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm) :
    levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm =
      max
          |((isHermitian_iff_isSymm).2 hCorrectionSymm).eigenvalues₀ ⟨0, by simpa using hn⟩|
          |((isHermitian_iff_isSymm).2 hCorrectionSymm).eigenvalues₀
              ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| /
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ :=
  rfl

end

end Chapter07Theorem738
