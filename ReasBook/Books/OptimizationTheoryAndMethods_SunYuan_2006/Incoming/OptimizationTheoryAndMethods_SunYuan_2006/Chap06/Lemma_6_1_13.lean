/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_12
import ReasLib.Optimization.Algorithms.TrustRegion.SteihaugCG.Identities

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Lemma_6_1_13.lean
Lemma 6.1.13 (1), equation (6.1.73). The cross-index pairing states that
`g_iᵀ d_j = -g_jᵀ v_j`.
The source declaration `SteihaugCGAlgorithm.gradient_searchDirection_eq_neg_gradient_preconditionedGradient`
is now `SteihaugCGAlgorithm.gradient_searchDirection_eq_neg_residualPairing`.
-/
#check (_root_.SteihaugCGAlgorithm.gradient_searchDirection_eq_neg_residualPairing :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {i j : ℕ} (hSymm : A.hessianApprox.IsSymm) (hij : i ≤ j)
    (hContinue : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hCurvatureNeZero :
      matrixQuadratic A.hessianApprox (A.searchDirection i) ≠ 0),
    dotProduct (A.gradient i) (A.searchDirection j) =
      -A.residualPairing j)

/- Lemma 6.1.13 (2), equation (6.1.74). The weighted pairing of the search directions.
-/
#check (_root_.SteihaugCGAlgorithm.searchDirection_weightMatrix_eq_ratio :
  ∀ {n : ℕ}
    (A : SteihaugCGAlgorithm n) {i j : ℕ} (hSymm : A.hessianApprox.IsSymm) (hij : i ≤ j)
    (hContinue : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hCurvatureNeZero :
      matrixQuadratic A.hessianApprox (A.searchDirection i) ≠ 0),
    dotProduct (A.searchDirection i) (A.weightMatrix.mulVec (A.searchDirection j)) =
      (A.residualPairing j / A.residualPairing i) *
        dotProduct (A.searchDirection i) (A.weightMatrix.mulVec (A.searchDirection i)))

/- Lemma 6.1.13 (3), equation (6.1.75). The exact decrement of the quadratic model.
-/
#check (_root_.SteihaugCGAlgorithm.quadraticModel_step_succ_eq_sub :
  ∀ {n : ℕ}
    (f : ℝ) (A : SteihaugCGAlgorithm n) (i : ℕ) (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < i → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < i → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < i → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration i),
    A.quadraticModel f (A.step (i + 1)) =
      A.quadraticModel f (A.step i) -
        (1 / 2 : ℝ) *
          (A.residualPairing i) ^ (2 : ℕ) /
            matrixQuadratic A.hessianApprox (A.searchDirection i))
