/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import ReasLib.Analysis.Matrix.WeightedGram
import ReasLib.Analysis.Matrix.WeightedGramDualNorm

section

open scoped PositiveDefMatrixNorm

variable {m n : ℕ}

/- Proposition 7.10 [Chapter7_1.json:56] concerns the weighted Gram matrix of a finite family
of vectors in `ℝⁿ` and the dual norm induced by a positive-definite matrix. The source notation
`B[a](w)` denotes the weighted Gram matrix `∑ᵢ wᵢ aᵢ aᵢᵀ` attached to the family `a`.
The notation `‖·‖[G,*]` denotes the dual of the norm from Definition 7.23. -/
#check (_root_.Matrix.weightedGram :
  (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_10.lean
Proposition 7.10 [Chapter7_1.json:56] (1). If the positive-definite matrix `G` is represented
as the weighted Gram matrix `B[a](weights.weights) = ∑ᵢ λᵢ aᵢ aᵢᵀ`, then
`G⁻¹ B[a](weights.weights) = Iₙ`. Substitute the weighted Gram representation from
Proposition 7.9 and multiply on the left by `G⁻¹`. -/
#check (_root_.Matrix.inv_mul_weightedGram_eq_one :
  ∀ (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    G.1 = Matrix.weightedGram a weights.weights →
      G.1⁻¹ * Matrix.weightedGram a weights.weights = (1 : Matrix (Fin n) (Fin n) ℝ))

/- Tracing the inverse matrix against the rank-one matrix `aᵢ aᵢᵀ` recovers the
squared dual norm `‖aᵢ‖[G,*]^2`. The trace reduces to the Euclidean quadratic form
of `G⁻¹` at `aᵢ`, which is nonnegative by positive definiteness. -/
#check (_root_.Matrix.trace_inv_mul_vecMulVec_eq_dualNorm_sq :
  ∀ (a : Fin m → EuclideanSpace ℝ (Fin n))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}) (i : Fin m),
    Matrix.trace (G.1⁻¹ * Matrix.vecMulVec (a i) (a i)) = ‖a i‖[G,*] ^ (2 : ℕ))

/- Proposition 7.10 [Chapter7_1.json:56] (2). Tracing the weighted Gram identity gives
`(n : ℝ) = ∑ᵢ λᵢ ‖aᵢ‖[G,*]^2`. Expand the weighted Gram sum under the trace, use
`Matrix.trace_one`, and identify each rank-one trace with its squared dual norm. -/
#check (_root_.Matrix.dim_eq_sum_weights_mul_dualNorm_sq :
  ∀ (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    G.1 = Matrix.weightedGram a weights.weights →
      (n : ℝ) = ∑ i : Fin m, weights.weights i * ‖a i‖[G,*] ^ (2 : ℕ))

/- Proposition 7.10 [Chapter7_1.json:56] (3). If every generator satisfies `‖aᵢ‖[G,*] ≤ r`,
the exact weighted identity implies `(n : ℝ) ≤ r^2`. The simplex supplies an index,
so nonnegativity of the dual norm forces `0 ≤ r`. Bound each squared dual norm by `r^2`
and use the simplex relation `∑ᵢ λᵢ = 1`. -/
#check (_root_.Matrix.dim_le_sq_of_dualNorm_le :
  ∀ (a : Fin m → EuclideanSpace ℝ (Fin n)) (weights : Convexity.StdSimplex ℝ (Fin m))
    (G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef}),
    (n : ℝ) = (∑ i : Fin m, weights.weights i * ‖a i‖[G,*] ^ (2 : ℕ)) →
      ∀ {r : ℝ}, (∀ i : Fin m, ‖a i‖[G,*] ≤ r) → (n : ℝ) ≤ r ^ (2 : ℕ))

end
