/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Theorem_9_3_2.lean
Chapter 9, Theorem 9.3.2 (1). Full column rank and positive definiteness of the reduced
Hessian imply nonsingularity of the signed KKT matrix.
-/
#check (_root_.kktMatrix_isUnit_of_reducedHessian_posDef :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    Function.Injective A.mulVec → IsReducedNullMatrix A Z →
    (Z.transpose * G * Z).PosDef → IsUnit (kktMatrix G A))

/- Chapter 9, Theorem 9.3.2 (2). Equation (9.3.46) has a unique KKT pair for the linear term
`g` and constraint target `b`. The signed block system has right-hand sides `(-g, -b)`. -/
#check (_root_.existsUnique_kktPair_of_reducedHessian_posDef :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) (g : Fin n → ℝ) (b : Fin m → ℝ),
    Function.Injective A.mulVec → IsReducedNullMatrix A Z →
    (Z.transpose * G * Z).PosDef →
    ∃! xLambda : (Fin n → ℝ) × (Fin m → ℝ),
      SatisfiesEqualityConstrainedQpKKTSystem G A (-g) (-b) xLambda.1 xLambda.2)
