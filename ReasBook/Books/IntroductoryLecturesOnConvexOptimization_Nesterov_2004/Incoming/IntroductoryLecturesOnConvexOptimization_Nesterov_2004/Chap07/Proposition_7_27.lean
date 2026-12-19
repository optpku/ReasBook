/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_44
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Algorithm_7_11
import ReasLib.Analysis.Matrix.SchattenGradient

open scoped BigOperators Gradient RealSymmetricMatrixSpace
open RealSymmetricMatrixSpace

variable {m n : ℕ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_27.lean
Proposition 7.27. For the symmetric coefficient sum A(y), the repeated-squaring outputs
are A(y)^(2^k) and A(y)^(2^k-1). The dyadic smoothing order is 2^(k-1), so the
smoothing value is half the trace of the first output raised to 2/2^k.
If that trace is nonzero, each gradient coordinate is twice the smoothing
value divided by that trace, times the trace of the second output multiplied by Aᵢ.

The coefficient map is the ambient matrix coefficient sum restricted to the symmetric
submodule. The even trace power is nonnegative, as it is the Frobenius self-pairing
of the half power. The gradient follows from the trace-power derivative, the
real-power chain rule at the nonzero trace, and evaluation on the Euclidean basis.
-/
#check (_root_.RealSymmetricMatrixSpace.dyadicSmoothing_hasGradientAt :
  ∀ (k : ℕ+) (A : Fin m → 𝕊^n) (y : EuclideanSpace ℝ (Fin m))
    (_ :
      Matrix.trace (repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)) ≠ 0),
    HasGradientAt
      (fun y' ↦
        squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
          (coefficientMap A y'))
      ((EuclideanSpace.equiv (Fin m) ℝ).symm <| fun i : Fin m ↦
        ((2 : ℝ) *
            squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
              (coefficientMap A y) /
            Matrix.trace
              (repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ))) *
          Matrix.trace
              (repeatedSquaringY (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) *
              (A i : Matrix (Fin n) (Fin n) ℝ)))
      y)

#check (_root_.RealSymmetricMatrixSpace.coefficientMap :
  (Fin m → 𝕊^n) → EuclideanSpace ℝ (Fin m) →ₗ[ℝ] 𝕊^n)

#check (_root_.RealSymmetricMatrixSpace.coe_coefficientMap_apply :
  ∀ (A : Fin m → 𝕊^n) (y : EuclideanSpace ℝ (Fin m)),
    (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i : Fin m, y i • (A i : Matrix (Fin n) (Fin n) ℝ))

#check (_root_.RealSymmetricMatrixSpace.coefficientMap_apply :
  ∀ (A : Fin m → 𝕊^n) (y : EuclideanSpace ℝ (Fin m)),
    coefficientMap A y = ∑ i : Fin m, y i • A i)

#check (_root_.RealSymmetricMatrixSpace.dyadicSmoothingOrder : ℕ+ → ℕ+)

#check (_root_.RealSymmetricMatrixSpace.two_mul_dyadicSmoothingOrder :
  ∀ k : ℕ+, 2 * (dyadicSmoothingOrder k : ℕ) = 2 ^ (k : ℕ))

section

variable (A : Fin m → 𝕊^n) (y : EuclideanSpace ℝ (Fin m))

/- The two closed forms specialize the monoid recursion to the ambient coefficient sum. -/
#check (_root_.repeatedSquaringX_eq_pow (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) :
  ∀ k : ℕ, repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) k =
    (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) ^ (2 ^ k))

#check (_root_.repeatedSquaringY_eq_pow_pred (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) :
  ∀ k : ℕ, repeatedSquaringY (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) k =
    (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) ^ (2 ^ k - 1))

end

/- The smoothing value as a power of the trace of A(y)^(2^k). -/
#check (_root_.RealSymmetricMatrixSpace.dyadicSmoothing_eq_tracePow :
  ∀ (k : ℕ+) (A : Fin m → 𝕊^n) (y : EuclideanSpace ℝ (Fin m)),
    squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
      (coefficientMap A y) =
      (1 / 2 : ℝ) *
        Real.rpow
          (Matrix.trace ((coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) ^ (2 ^ (k : ℕ))))
          ((2 : ℝ) / (2 ^ (k : ℕ) : ℝ)))

/- Substituting the first closed form gives the smoothing value in terms of X_k. -/
#check (_root_.RealSymmetricMatrixSpace.dyadicSmoothing_eq_traceIterate :
  ∀ (k : ℕ+) (A : Fin m → 𝕊^n) (y : EuclideanSpace ℝ (Fin m)),
    squaredLpMatrixNormSmoothing (dyadicSmoothingOrder k)
      (coefficientMap A y) =
      (1 / 2 : ℝ) *
        Real.rpow
          (Matrix.trace (repeatedSquaringX (coefficientMap A y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)))
          ((2 : ℝ) / (2 ^ (k : ℕ) : ℝ)))
