/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_25
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter05Theorem5425
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-043-L91
recall _root_.quasiNewton_superlinearErrorRatio_tendsto_zero_iff (f : Point → ℝ)
    (x : ℕ → Point)
    (B BInv : ℕ → MatrixN)
    (g : ℕ → Point)
    (α : ℕ → ℝ)
    (xStar : Point)
    (h_gradient : ∀ k : ℕ, HasGradientAt f (g k) (x k))
    (h_inverse : ∀ k : ℕ, BInv k * B k = 1 ∧ B k * BInv k = 1)
    (h_update :
      ∀ k : ℕ,
        x (k + 1) = x k - α k • Matrix.toEuclideanLin (BInv k) (g k))
    (hx_tendsto : Tendsto x atTop (nhds xStar))
    (h_stationary : gradient f xStar = 0)
    (h_hessian :
      HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f xStar))
        xStar)
    (h_posDef : (quasiNewtonHessianMatrix f xStar).PosDef)
    (h_errorRatio_denominator_ne :
      ∀ᶠ k in atTop, ‖x k - xStar‖ ≠ 0)
    (h_searchDirection_ne :
      ∀ᶠ k in atTop, Matrix.toEuclideanLin (BInv k) (g k) ≠ 0)
    (h_hessianDirection_ne :
      ∀ᶠ k in atTop,
        Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k) ≠ 0)
    (h_curvatureRatio_denominator_ne :
      ∀ᶠ k in atTop,
        α k * dotProduct (x (k + 1) - x k) (g (k + 1) - g k) ≠ 0) :
    Tendsto (qErrorRatio x xStar 1) atTop (nhds (0 : ℝ)) ↔
      Tendsto
          (fun k : ℕ ↦
            (Real.cos
              (InnerProductGeometry.angle
                (Matrix.toEuclideanLin (BInv k) (g k))
                (-Matrix.toEuclideanLin ((quasiNewtonHessianMatrix f xStar)⁻¹) (g k)))) ^
              (2 : ℕ))
          atTop
          (nhds (1 : ℝ)) ∧
        Tendsto (quasiNewtonCurvatureRatio x B g α) atTop (nhds (1 : ℝ))

end Chapter05Theorem5425
end
