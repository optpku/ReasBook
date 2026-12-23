/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Algorithm_4_2_extra_1
import Mathlib.Tactic.Recall

section QuadraticStepSize
variable {n : ℕ}
local notation "Point" => ConjugateGradientPoint n
variable {f : (ConjugateGradientPoint n) → ℝ}

-- S-017-L303
recall _root_.quadratic_stepSize_eq (A : ConjugateGradientIterativeScheme Point f)
    (G : Matrix (Fin n) (Fin n) ℝ) (b : Point) {k : ℕ}
    (h_nonterminal : A.g k ≠ 0)
    (h_gradient :
      ∀ x : Point, HasGradientAt f (Matrix.toEuclideanLin G x + b) x)
    (h_curvature : 0 < dotProduct (A.d k) (Matrix.toEuclideanLin G (A.d k)))
    (h_descent : dotProduct (A.g k) (A.d k) < 0) :
    A.α k = quadraticConjugateGradientStepSize G (A.g k) (A.d k)

end QuadraticStepSize
