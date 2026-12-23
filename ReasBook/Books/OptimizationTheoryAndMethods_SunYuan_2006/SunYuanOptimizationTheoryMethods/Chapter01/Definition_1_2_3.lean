/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_1
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import ReasLib.Analysis.Normed.VectorNorm
import ReasLib.Analysis.Matrix.SpectrumExtrema
import ReasLib.Analysis.Matrix.Frobenius
import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import ReasLib.Analysis.Matrix.EnergyNorm
import ReasLib.Analysis.Matrix.OperatorNorm
import ReasLib.Analysis.Normed.Lp.CoordinateNorm
import Mathlib.Tactic.Recall

open Matrix
open Matrix.IsHermitian

noncomputable section

-- Semantic recall hits verified for this item: `IsVectorNorm`, `‖·‖₁`, `‖·‖₂`,
-- `‖·‖∞`, `ellipsoidNorm`, `Matrix.frobenius_norm_def`,
-- `Matrix.l2_opNorm_mulVec`, `Matrix.IsHermitian.eigenvalues`, and
-- `Matrix.PosDef.eigenvalues_pos`.

#check @_root_.EquivalentVectorNorms

#check @_root_.equivalentVectorNorms_iff

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

#check @_root_.matrixL2OperatorNorm

notation3:max "‖" A "‖₂" => matrixL2OperatorNorm A

end L2OperatorNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

#check @_root_.matrixFrobeniusNorm

notation3:max "‖" A "‖_F" => matrixFrobeniusNorm A

end FrobeniusNorm

section ElementwiseNorm

open scoped Matrix.Norms.Elementwise

#check @_root_.matrixMaxEntryNorm

end ElementwiseNorm

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- The matrix `ℓ∞` norm, given by the largest absolute row sum. -/
abbrev matrixInfinityNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖A‖

/-- The matrix `ℓ₁` norm, obtained from the `ℓ∞` operator norm of the transpose. -/
abbrev matrixOneNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖Aᵀ‖

notation3:max "‖" A "‖∞" => matrixInfinityNorm A
notation3:max "‖" A "‖₁" => matrixOneNorm A

lemma matrixOneNorm_eq_transpose_infty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixOneNorm A = matrixInfinityNorm Aᵀ := rfl

recall _root_.matrixOneNorm_eq_matrixInfinityNorm_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖₁ = ‖Aᵀ‖∞

end OperatorNorm

/-- The eigenvalue family of a positive-definite real matrix, viewed through its Hermitian
structure. -/
def posDefEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    Fin n → ℝ :=
  eigenvalues hA.isHermitian

/-- Expands `posDefEigenvalues` into the Hermitian eigenvalue family attached to `A`. -/
@[simp] theorem posDefEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    posDefEigenvalues A hA = eigenvalues hA.isHermitian :=
  rfl

recall _root_.isLeast_posDefEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (lambdaMin : ℝ) :
    IsLeast (Set.range (posDefEigenvalues A hA)) lambdaMin ↔
      (∃ i, posDefEigenvalues A hA i = lambdaMin) ∧
        ∀ i, lambdaMin ≤ posDefEigenvalues A hA i

recall _root_.isGreatest_posDefEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (lambdaMax : ℝ) :
    IsGreatest (Set.range (posDefEigenvalues A hA)) lambdaMax ↔
      (∃ i, posDefEigenvalues A hA i = lambdaMax) ∧
        ∀ i, posDefEigenvalues A hA i ≤ lambdaMax

-- The source restatement `(1.2.25)` is already covered by the next two atomic vector inequalities.

#check @_root_.vectorTwoNorm_le_vectorOneNorm

#check @_root_.vectorOneNorm_le_sqrt_mul_vectorTwoNorm

#check @_root_.vectorInfNorm_le_vectorTwoNorm

#check @_root_.vectorTwoNorm_le_sqrt_mul_vectorInfNorm

#check @_root_.vectorInfNorm_le_vectorOneNorm

#check @_root_.vectorOneNorm_le_nat_mul_vectorInfNorm

section

open scoped Matrix.Norms.Frobenius

#check @_root_.matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm

/-- Helper for Chapter01 Definition 1.2.3: each column has Euclidean norm at most the matrix `ℓ₂`
operator norm. -/
lemma columnVectorTwoNorm_le_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖A.col j‖₂ ≤ ‖A‖₂ := by
  let e : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hMul := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 e)
  have hVector :
      ‖WithLp.toLp 2 (A.mulVec e)‖ ≤ matrixL2OperatorNorm A * ‖WithLp.toLp 2 e‖ := by
    -- Evaluate the operator norm on the `j`th basis vector.
    simpa [matrixL2OperatorNorm, Matrix.toLpLin_apply, e] using hMul
  have hBasis : ‖WithLp.toLp 2 e‖ = 1 := by
    -- The Euclidean norm of a standard basis vector is `1`.
    simp [e]
  simpa [matrixL2OperatorNorm, l2Norm, lpNorm, e, hBasis] using hVector

recall _root_.leastPosDefEigenvalue_le_euclideanRayleighQuotient {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range (posDefEigenvalues A hA)) lambdaMin) :
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      lambdaMin ≤ inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2

/-- Helper for Chapter01 Definition 1.2.3: any greatest positive-definite eigenvalue is an upper
bound for the Euclidean Rayleigh quotient of `A`. -/
lemma euclideanRayleighQuotient_le_greatestPosDefEigenvalue {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range (posDefEigenvalues A hA)) lambdaMax) :
    ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
      inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2 ≤ lambdaMax := by
  intro u hu
  let Tlin := A.toEuclideanLin
  let T := Tlin.toContinuousLinearMap
  have hSymm : Tlin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  -- The maximizing Rayleigh quotient of the symmetric Euclidean operator is an eigenvalue.
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨u, 0, hu⟩⟩
  let s : ℝ := ⨆ x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 },
    inner ℝ (Tlin x) x / ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2
  have hs_eigen : Module.End.HasEigenvalue Tlin s := by
    simpa [s, Tlin] using LinearMap.IsSymmetric.hasEigenvalue_iSup_of_finiteDimensional hSymm
  have hs_spec : s ∈ spectrum ℝ A := by
    rw [← Matrix.spectrum_toLpLin (p := 2)]
    exact hs_eigen.mem_spectrum
  have hs_mem_range : s ∈ Set.range (posDefEigenvalues A hA) := by
    rw [hA.isHermitian.spectrum_eq_image_range] at hs_spec
    simpa [posDefEigenvalues_def] using hs_spec
  have hs_le : s ≤ lambdaMax := hLambdaMax.2 hs_mem_range
  have hs_bdd :
      BddAbove (Set.range fun x : { x : EuclideanSpace ℝ (Fin n) // x ≠ 0 } ↦
        inner ℝ (Tlin x) x / ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    -- A Rayleigh quotient is bounded above by the operator norm.
    refine ⟨‖T‖, ?_⟩
    rintro y ⟨x, rfl⟩
    simpa [T, Tlin, ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply] using
      le_trans (le_abs_self (T.rayleighQuotient x)) (T.rayleighQuotient_le_norm x)
  -- The supremum Rayleigh value bounds every nonzero vector from above.
  calc
    inner ℝ (Tlin u) u / ‖u‖ ^ 2 ≤ s := by
      exact le_ciSup hs_bdd ⟨u, hu⟩
    _ ≤ lambdaMax := hs_le

/-- Helper for Chapter01 Definition 1.2.3: the Euclidean matrix action computes the quadratic form
`xᵀ A x` on coordinate vectors. -/
lemma toEuclideanLin_inner_eq_dotProduct_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    inner ℝ (A.toEuclideanLin (WithLp.toLp 2 x)) (WithLp.toLp 2 x) = x ⬝ᵥ (A *ᵥ x) := by
  -- Rewrite `toEuclideanLin` through the owner-level continuous linear map and evaluate its inner
  -- product formula on the same Euclidean vector twice.
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simpa [real_inner_comm] using Matrix.inner_toEuclideanCLM A (WithLp.toLp 2 x) (WithLp.toLp 2 x)

/-- Helper for Chapter01 Definition 1.2.3: the Euclidean inner product on `WithLp 2` coordinate
vectors is the usual dot product. -/
lemma toLpInner_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    inner ℝ (WithLp.toLp (2 : ENNReal) u) (WithLp.toLp (2 : ENNReal) v) = u ⬝ᵥ v := by
  -- Rewrite the Euclidean `WithLp` inner product to the coordinate dot product once.
  rw [EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct_comm]

/-- Helper for Chapter01 Definition 1.2.3: the matrix `ℓ₂` operator norm is the operator norm of
the associated Euclidean continuous linear map. -/
lemma matrixL2OperatorNorm_eq_rectangularEuclideanOpNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖₂ =
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap) A‖ := by
  -- Keep the public theorem bodies in the bundled continuous-linear-map spelling.
  simpa [matrixL2OperatorNorm] using (Matrix.l2_opNorm_def A)

/-- Helper for Chapter01 Definition 1.2.3: the Frobenius norm is the square root of the sum of
the squared Euclidean column norms. -/
lemma matrixFrobeniusNorm_eq_sqrt_sum_columnVectorTwoNorm_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖_F = Real.sqrt (∑ j : Fin n, ‖A.col j‖₂ ^ 2) := by
  have hcols :
      ∑ j : Fin n, ‖A.col j‖₂ ^ 2 = ∑ j : Fin n, ∑ i : Fin m, ‖A i j‖ ^ (2 : ℝ) := by
    -- Square each column `ℓ₂` norm once, then rewrite it to the coordinate square sum.
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [l2Norm_eq_sqrt_sum_sq]
    calc
      (Real.sqrt (∑ i : Fin m, |A.col j i| ^ 2)) ^ 2 = ∑ i : Fin m, |A.col j i| ^ 2 := by
        exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)
      _ = ∑ i : Fin m, ‖A i j‖ ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [Matrix.col_apply, Real.norm_eq_abs]
  have hFrob :
      ‖A‖_F = (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    -- Expand the owner-level Frobenius formula before commuting the finite sums.
    simpa [matrixFrobeniusNorm] using (Matrix.frobenius_norm_def A)
  rw [hFrob, ← Real.sqrt_eq_rpow, Finset.sum_comm]
  exact congrArg Real.sqrt hcols.symm

/-- Helper for Chapter01 Definition 1.2.3: the Frobenius norm square is the sum of the column
`ℓ₂` norm squares. -/
lemma matrixFrobeniusNorm_sq_eq_sum_columnVectorTwoNorm_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖_F ^ 2 = ∑ j : Fin n, ‖A.col j‖₂ ^ 2 := by
  -- First move to the stable square-root normal form, then square both sides once.
  rw [matrixFrobeniusNorm_eq_sqrt_sum_columnVectorTwoNorm_sq]
  simpa [pow_two] using
    (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖A.col j‖₂))

/-- Helper for Chapter01 Definition 1.2.3: each row has `ℓ₁` norm at most `sqrt n * ‖A‖₂`. -/
lemma rowVectorOneNorm_le_sqrt_cols_mul_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖fun j : Fin n => A i j‖₁ ≤ Real.sqrt (n : ℝ) * ‖A‖₂ := by
  have hRowTwo : ‖A.row i‖₂ ≤ ‖A‖₂ := by
    -- Rewrite the row as a transpose column so the existing column estimate applies directly.
    simpa [Matrix.col_transpose] using
      (columnVectorTwoNorm_le_matrixL2OperatorNorm (A := Aᵀ) i).trans_eq
        (Matrix.l2_opNorm_conjTranspose A)
  -- Compare the row `ℓ₁` norm to its `ℓ₂` norm, then transport the `ℓ₂` bound from the
  -- transpose column estimate.
  calc
    ‖fun j : Fin n => A i j‖₁ = ‖A.row i‖₁ := by rfl
    _ ≤ Real.sqrt (n : ℝ) * ‖A.row i‖₂ := vectorOneNorm_le_sqrt_mul_vectorTwoNorm (A.row i)
    _ ≤ Real.sqrt (n : ℝ) * ‖A‖₂ := by gcongr

recall _root_.matrixInfinityNorm_le_of_rowVectorOneNorm_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i, ‖A.row i‖₁ ≤ C) :
    ‖A‖∞ ≤ C

/-- Helper for Chapter01 Definition 1.2.3: each column is bounded by `sqrt m` times the maximum
entry norm. -/
lemma columnVectorTwoNorm_le_sqrt_rows_mul_matrixMaxEntryNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖A.col j‖₂ ≤ Real.sqrt (m : ℝ) * matrixMaxEntryNorm A := by
  have hmaxnonneg : 0 ≤ matrixMaxEntryNorm A := by
    -- The elementwise matrix norm is a supremum norm, so it is manifestly nonnegative.
    unfold matrixMaxEntryNorm
    rw [Matrix.norm_def]
    exact norm_nonneg _
  calc
    ‖A.col j‖₂ ≤ Real.sqrt (m : ℝ) * ‖A.col j‖∞ := by
      -- First move from the Euclidean column norm to the column sup norm.
      exact vectorTwoNorm_le_sqrt_mul_vectorInfNorm (A.col j)
    _ ≤ Real.sqrt (m : ℝ) * matrixMaxEntryNorm A := by
      -- Then each column entry is bounded by the elementwise matrix supremum norm.
      gcongr
      rw [linftyNorm_eq_iSup_abs]
      refine Real.iSup_le ?_ hmaxnonneg
      intro i
      simpa [matrixMaxEntryNorm, Matrix.col_apply, Real.norm_eq_abs] using
        (Matrix.norm_entry_le_entrywise_sup_norm (A := A) (i := i) (j := j))

#check @_root_.matrixFrobeniusNorm_le_sqrt_mul_matrixMaxEntryNorm

end

recall _root_.sqrt_lambdaMin_mul_vectorTwoNorm_le_matrixInducedVectorNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMin : ℝ)
    (hLambdaMin : IsLeast (Set.range (posDefEigenvalues A hA)) lambdaMin)
    (x : Fin n → ℝ) :
    Real.sqrt lambdaMin * ‖x‖₂ ≤
      ellipsoidNorm A x

recall _root_.matrixInducedVectorNorm_le_sqrt_lambdaMax_mul_vectorTwoNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (lambdaMax : ℝ)
    (hLambdaMax : IsGreatest (Set.range (posDefEigenvalues A hA)) lambdaMax)
    (x : Fin n → ℝ) :
    ellipsoidNorm A x ≤
      Real.sqrt lambdaMax * ‖x‖₂

/-- For Chapter01 Definition 1.2.3 (10): the source inequality `‖A‖₂ ≤ ‖A‖_F` for real matrices. -/
theorem matrixL2OperatorNorm_le_matrixFrobeniusNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖₂ ≤ ‖A‖_F := by
  have hFnonneg : 0 ≤ ‖A‖_F := by
    rw [matrixFrobeniusNorm_eq_sqrt_sum_columnVectorTwoNorm_sq]
    exact Real.sqrt_nonneg _
  rw [matrixL2OperatorNorm_eq_rectangularEuclideanOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hFnonneg ?_
  intro x
  -- Evaluate the operator norm bound on an arbitrary Euclidean vector and transport to `mulVec`.
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖A‖_F * ‖x‖
  simpa [l2Norm, lpNorm] using
    (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm A x.ofLp)

#check @_root_.matrixFrobeniusNorm_le_sqrt_cols_mul_matrixL2OperatorNorm

#check @_root_.matrixMaxEntryNorm_le_matrixL2OperatorNorm

#check @_root_.matrixL2OperatorNorm_le_sqrt_mul_matrixMaxEntryNorm

/-- For Chapter01 Definition 1.2.3 (14): the source lower bound `(1 / sqrt n) * ‖A‖∞ ≤ ‖A‖₂`. -/
theorem one_div_sqrt_cols_mul_matrixInfinityNorm_le_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / Real.sqrt (n : ℝ)) * ‖A‖∞ ≤ ‖A‖₂ := by
  have hOpnonneg : 0 ≤ ‖A‖₂ := by
    rw [matrixL2OperatorNorm_eq_rectangularEuclideanOpNorm]
    exact norm_nonneg _
  have hrows : ∀ i : Fin m, ‖A.row i‖₁ ≤ Real.sqrt (n : ℝ) * ‖A‖₂ := by
    intro i
    exact rowVectorOneNorm_le_sqrt_cols_mul_matrixL2OperatorNorm A i
  have hinf : ‖A‖∞ ≤ Real.sqrt (n : ℝ) * ‖A‖₂ := by
    -- First prove the stronger undivided row-sum bound on `‖A‖∞`.
    exact matrixInfinityNorm_le_of_rowVectorOneNorm_le A _
      (mul_nonneg (Real.sqrt_nonneg _) hOpnonneg) hrows
  by_cases hn : n = 0
  · -- In the zero-column case the left side vanishes.
    subst hn
    simpa only [CharP.cast_eq_zero, Real.sqrt_zero, div_zero, zero_mul, ge_iff_le] using hOpnonneg
  · have hs : Real.sqrt (n : ℝ) ≠ 0 := by
      exact Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 (Nat.pos_iff_ne_zero.mpr hn))
    calc
      (1 / Real.sqrt (n : ℝ)) * ‖A‖∞ ≤
          (1 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * ‖A‖₂) := by
            gcongr
      _ = ‖A‖₂ := by
        field_simp [hs]

/-- For Chapter01 Definition 1.2.3 (15): the source upper bound `‖A‖₂ ≤ sqrt m * ‖A‖∞`. -/
theorem matrixL2OperatorNorm_le_sqrt_rows_mul_matrixInfinityNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖₂ ≤ Real.sqrt (m : ℝ) * ‖A‖∞ := by
  have hInftyNonneg : 0 ≤ ‖A‖∞ := by
    -- Unfold the owner formula once to record nonnegativity on the public surface.
    unfold matrixInfinityNorm
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast
      (show (0 : NNReal) ≤ Finset.univ.sup fun i : Fin m => ∑ j : Fin n, ‖A i j‖₊ by
        exact bot_le)
  rw [matrixL2OperatorNorm_eq_rectangularEuclideanOpNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hInftyNonneg) ?_
  intro x
  change ‖A.toEuclideanLin x‖ ≤ Real.sqrt (m : ℝ) * ‖A‖∞ * ‖x‖
  change ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ Real.sqrt (m : ℝ) * ‖A‖∞ * ‖x‖
  calc
    ‖A *ᵥ x.ofLp‖₂ ≤ Real.sqrt (m : ℝ) * ‖A *ᵥ x.ofLp‖∞ := by
      -- Compare the image vector's Euclidean norm to its sup norm.
      exact vectorTwoNorm_le_sqrt_mul_vectorInfNorm (A *ᵥ x.ofLp)
    _ ≤ Real.sqrt (m : ℝ) * (‖A‖∞ * ‖x.ofLp‖∞) := by
      -- Then bound the image sup norm by the matrix `ℓ∞` norm times the input sup norm.
      gcongr
      simpa [matrixInfinityNorm, linftyNorm, lpNorm] using (Matrix.linfty_opNorm_mulVec A x.ofLp)
    _ ≤ Real.sqrt (m : ℝ) * (‖A‖∞ * ‖x.ofLp‖₂) := by
      -- Finally compare the input sup norm to its Euclidean norm.
      gcongr
      exact vectorInfNorm_le_vectorTwoNorm x.ofLp
    _ = Real.sqrt (m : ℝ) * ‖A‖∞ * ‖x‖ := by
      simp [l2Norm, lpNorm, mul_assoc, mul_left_comm, mul_comm]

/-- For Chapter01 Definition 1.2.3 (16): the source lower bound `(1 / sqrt m) * ‖A‖₁ ≤ ‖A‖₂`. -/
theorem one_div_sqrt_rows_mul_matrixOneNorm_le_matrixL2OperatorNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (1 / Real.sqrt (m : ℝ)) * ‖A‖₁ ≤ ‖A‖₂ := by
  have hTranspose :
      (1 / Real.sqrt (m : ℝ)) * ‖Aᵀ‖∞ ≤ ‖Aᵀ‖₂ :=
    one_div_sqrt_cols_mul_matrixInfinityNorm_le_matrixL2OperatorNorm Aᵀ
  have hOpTranspose : ‖Aᵀ‖₂ = ‖A‖₂ := by
    simpa using Matrix.l2_opNorm_conjTranspose A
  -- Reduce the `ℓ₁` statement to the transpose `ℓ∞` statement.
  simpa [matrixOneNorm_eq_matrixInfinityNorm_transpose, hOpTranspose] using hTranspose

/-- For Chapter01 Definition 1.2.3 (17): the source upper bound `‖A‖₂ ≤ sqrt n * ‖A‖₁`. -/
theorem matrixL2OperatorNorm_le_sqrt_cols_mul_matrixOneNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖₂ ≤ Real.sqrt (n : ℝ) * ‖A‖₁ := by
  have hTranspose : ‖Aᵀ‖₂ ≤ Real.sqrt (n : ℝ) * ‖Aᵀ‖∞ :=
    matrixL2OperatorNorm_le_sqrt_rows_mul_matrixInfinityNorm Aᵀ
  have hOpTranspose : ‖Aᵀ‖₂ = ‖A‖₂ := by
    simpa using Matrix.l2_opNorm_conjTranspose A
  -- Reduce the `ℓ₁` statement to the transpose `ℓ∞` statement.
  simpa [matrixOneNorm_eq_matrixInfinityNorm_transpose, hOpTranspose] using hTranspose
