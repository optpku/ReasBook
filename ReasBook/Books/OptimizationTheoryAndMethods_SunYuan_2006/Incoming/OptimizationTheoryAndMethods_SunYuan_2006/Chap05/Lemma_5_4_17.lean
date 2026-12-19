/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import ReasLib.Analysis.Normed.LinearMap
import ReasLib.Optimization.QuasiNewton.InverseSecant

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-
The inverse-secant residual estimates and Frobenius right-multiplication bounds use
`Matrix.toEuclideanLin` for the Euclidean action of a matrix. The curvature bounds
come from intrinsic real inner-product inequalities and the normalized angle bound
comes from the continuous linear map operator norm.
-/

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- The inner-product bounds underlying Lemma 5.4.17 (1): if `v` stays within
`β * ‖u‖` of `u`, then `⟪u, v⟫_ℝ` lies between `(1 - β) * ‖u‖ ^ 2` and
`(1 + β) * ‖u‖ ^ 2`. -/
#check (_root_.InnerProductSpace.real_inner_bounds_of_norm_sub_le :
    ∀ (u v : E) (β : ℝ) (hclose : ‖v - u‖ ≤ β * ‖u‖),
    (1 - β) * ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ ∧
      ⟪u, v⟫_ℝ ≤ (1 + β) * ‖u‖ ^ 2)

/- Rewriting `InnerProductSpace.real_inner_pos_of_norm_sub_le` through the Chapter 5 owner
`satisfiesCurvatureCondition`. -/
#check (_root_.QuasiNewton.curvature_of_norm_sub_le :
    ∀ (u v : E) (β : ℝ) (hβ : β < 1)
    (hclose : ‖v - u‖ ≤ β * ‖u‖) (hu : u ≠ 0),
    satisfiesCurvatureCondition u v)

end Intrinsic

section OperatorEstimate

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/- The normalized operator-apply ratio for a continuous linear map always belongs to `[0, 1]`. -/
#check (_root_.ContinuousLinearMap.norm_apply_div_norm_mul_norm_mem_Icc :
    ∀ (A : E →L[ℝ] F) (u : E),
    ‖A u‖ / (‖A‖ * ‖u‖) ∈ Set.Icc (0 : ℝ) 1)

end OperatorEstimate

section EuclideanMatrix

variable {n : ℕ}

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Lemma_5_4_17.lean
Chapter05 Lemma 5.4.17 (1): if `M` is symmetric and nonsingular and
`‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖`, then the curvature pairing `dotProduct s y`
lies between `(1 - β) * ‖M⁻¹ s‖ ^ 2` and `(1 + β) * ‖M⁻¹ s‖ ^ 2`. This is the Euclidean
matrix bridge of `InnerProductSpace.real_inner_bounds_of_norm_sub_le`, specialized to
`u = (M⁻¹).toEuclideanLin s` and `v = M.toEuclideanLin y`. -/
#check (_root_.QuasiNewton.dotProduct_bounds_of_inverse_secant_residual :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖),
    (1 - β) * ‖(M⁻¹).toEuclideanLin s‖ ^ 2 ≤ dotProduct s y ∧
      dotProduct s y ≤ (1 + β) * ‖(M⁻¹).toEuclideanLin s‖ ^ 2)

/- Chapter05 Lemma 5.4.17 (2): for `β ∈ [0, 1 / 3]`, the scalar
`(1 - 2 * β) / (1 - β^2)` belongs to `[3 / 8, 1]`. -/
#check (_root_.Matrix.rank_one_contraction_coefficient_mem_Icc :
    ∀ (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3)),
    (1 - 2 * β) / (1 - β ^ 2) ∈ Set.Icc (3 / 8 : ℝ) 1)

/- If `M` is symmetric and nonsingular, `β < 1`,
`‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖`, and `M⁻¹ s ≠ 0`, then the secant data `(s, y)` satisfy
the Chapter 5 curvature condition. This is the source-facing owner statement for the positivity
part of Lemma 5.4.17. -/
#check (_root_.QuasiNewton.curvature_of_inverse_secant_residual :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β < 1)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0),
    satisfiesCurvatureCondition s y)

/- Dot-product restatement of
`QuasiNewton.curvature_of_inverse_secant_residual`. -/
#check (_root_.QuasiNewton.dotProduct_pos_of_inverse_secant_residual :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β < 1)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0),
    0 < dotProduct s y)

/- The matrix formulas in Lemma 5.4.17 (4) and (5) use the denominator `dotProduct y s`;
this nonzeroness is the direct scalar bridge from the canonical curvature positivity statement
`QuasiNewton.dotProduct_pos_of_inverse_secant_residual`. -/
#check (_root_.QuasiNewton.dotProduct_ne_zero_of_inverse_secant_residual :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β < 1)
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0),
    dotProduct y s ≠ 0)

/- Chapter05 Lemma 5.4.17 (3): the normalized Frobenius-angle quantity
`‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖)` belongs to `[0, 1]`. This is the matrix/Frobenius bridge of the
canonical operator-norm estimate `ContinuousLinearMap.norm_apply_div_norm_mul_norm_mem_Icc` for
`E.toEuclideanLin.toContinuousLinearMap`, together with
`Matrix.toEuclideanLin_opNorm_le_frobenius_norm`. -/
#check (_root_.Matrix.norm_apply_div_frobenius_norm_mul_norm_mem_Icc :
    ∀ (E : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)),
    ‖E.toEuclideanLin u‖ / (‖E‖ * ‖u‖) ∈ Set.Icc (0 : ℝ) 1)

/- Helper for Chapter05 Lemma 5.4.17: the Frobenius norm of a rank-one matrix
`Matrix.vecMulVec u v` is exactly the product `‖u‖ * ‖v‖`. -/
#check (_root_.Matrix.frobenius_norm_vecMulVec_eq :
    ∀ (u v : EuclideanSpace ℝ (Fin n)),
    ‖Matrix.vecMulVec u v‖ = ‖u‖ * ‖v‖)

/- Helper for Chapter05 Lemma 5.4.17: right multiplication by the source projector
`I - ρ⁻¹ uuᵀ` is the rank-one correction `E - ρ⁻¹ (E u) uᵀ`. -/
#check (_root_.Matrix.mul_one_sub_inv_smul_vecMulVec_self :
    ∀ (E : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
    E * (1 - ρ⁻¹ • Matrix.vecMulVec u u) =
      E - ρ⁻¹ • Matrix.vecMulVec (E.toEuclideanLin u) u)

/- Helper for Chapter05 Lemma 5.4.17: the projector `I - ρ⁻¹ uuᵀ` has the exact Frobenius
square identity from the source proof. -/
#check (_root_.Matrix.frobenius_norm_right_mul_rank_one_sq :
    ∀ (E : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
    ‖E * (1 - ρ⁻¹ • Matrix.vecMulVec u u)‖ ^ 2 =
      ‖E‖ ^ 2 + ((-2 * ρ + ‖u‖ ^ 2) / ρ ^ 2) * ‖E.toEuclideanLin u‖ ^ 2)

/- Chapter05 Lemma 5.4.17 (4): if `M` is symmetric and nonsingular, `β ∈ [0, 1 / 3]`,
`‖M y - M⁻¹ s‖ ≤ β * ‖M⁻¹ s‖`, and `M⁻¹ s ≠ 0`, then
`‖E * (1 - (dotProduct y s)⁻¹ • Matrix.vecMulVec (M⁻¹ s) (M⁻¹ s))‖ ≤
  Real.sqrt (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
    (‖E.toEuclideanLin ((M⁻¹).toEuclideanLin s)‖ / (‖E‖ * ‖(M⁻¹).toEuclideanLin s‖)) ^ 2) * ‖E‖`,
and the curvature denominator nonzeroness is derived from
`QuasiNewton.dotProduct_ne_zero_of_inverse_secant_residual`. -/
#check (_root_.QuasiNewton.frobenius_norm_right_mul_self_of_inverse_secant_residual :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3))
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ),
    ‖E *
        (1 - (dotProduct y s)⁻¹ •
          Matrix.vecMulVec ((M⁻¹).toEuclideanLin s) ((M⁻¹).toEuclideanLin s))‖ ≤
      Real.sqrt
          (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
            (‖E.toEuclideanLin ((M⁻¹).toEuclideanLin s)‖ / (‖E‖ * ‖(M⁻¹).toEuclideanLin s‖)) ^
              2) * ‖E‖)

/- Chapter05 Lemma 5.4.17 (5): under the hypotheses of
`QuasiNewton.frobenius_norm_right_mul_self_of_inverse_secant_residual`, the mixed rank-one factor with
`(M.toEuclideanLin y)ᵀ` satisfies
`‖E * (1 - (dotProduct y s)⁻¹ • Matrix.vecMulVec (M⁻¹ s) (M y))‖ ≤
  (Real.sqrt (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
      (‖E.toEuclideanLin ((M⁻¹).toEuclideanLin s)‖ / (‖E‖ * ‖(M⁻¹).toEuclideanLin s‖)) ^ 2) +
    (1 - β)⁻¹ * ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ / ‖(M⁻¹).toEuclideanLin s‖) * ‖E‖`;
the denominator `dotProduct y s ≠ 0` is derived from
`QuasiNewton.dotProduct_ne_zero_of_inverse_secant_residual`. -/
#check (_root_.QuasiNewton.frobenius_norm_right_mul_mixed_of_inverse_secant_residual :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) (hMdet : IsUnit M.det)
    (β : ℝ) (hβ : β ∈ Set.Icc (0 : ℝ) (1 / 3))
    (s y : EuclideanSpace ℝ (Fin n))
    (hres : ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ ≤ β * ‖(M⁻¹).toEuclideanLin s‖)
    (hMs : (M⁻¹).toEuclideanLin s ≠ 0)
    (E : Matrix (Fin n) (Fin n) ℝ),
    ‖E *
        (1 - (dotProduct y s)⁻¹ •
          Matrix.vecMulVec ((M⁻¹).toEuclideanLin s) (M.toEuclideanLin y))‖ ≤
      (Real.sqrt
            (1 - ((1 - 2 * β) / (1 - β ^ 2)) *
              (‖E.toEuclideanLin ((M⁻¹).toEuclideanLin s)‖ / (‖E‖ * ‖(M⁻¹).toEuclideanLin s‖)) ^
                2) +
          (1 - β)⁻¹ * ‖M.toEuclideanLin y - (M⁻¹).toEuclideanLin s‖ /
            ‖(M⁻¹).toEuclideanLin s‖) * ‖E‖)

end EuclideanMatrix
