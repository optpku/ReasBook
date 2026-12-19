/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_1
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

import ReasLib.Analysis.Matrix.Norm
import ReasLib.Analysis.Matrix.InducedNorm
import ReasLib.Analysis.Matrix.LpOperatorNorm
import ReasLib.Analysis.Matrix.WeightedNorm
import ReasLib.Analysis.Matrix.Frobenius
import ReasLib.Analysis.Matrix.FrobeniusOperatorNorm
import ReasLib.LinearAlgebra.Matrix.Trace

open Matrix
open scoped BigOperators Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_2.lean
For Chapter01 Definition 1.2.2 (1), a map `matrixNorm : Matrix m n ℝ → ℝ` is a matrix norm if it
is nonnegative, vanishes exactly at `0`, is absolutely homogeneous, and satisfies the triangle
inequality.
-/
#check (@_root_.isMatrixNorm_iff : ∀ {m n : Type} [Fintype m] [Fintype n]
    (matrixNorm : Matrix m n ℝ → ℝ),
    IsMatrixNorm matrixNorm ↔
      (∀ A, 0 ≤ matrixNorm A) ∧
        (∀ A, matrixNorm A = 0 ↔ A = 0) ∧
        (∀ (α : ℝ) (A : Matrix m n ℝ), matrixNorm (α • A) = |α| * matrixNorm A) ∧
        ∀ A B : Matrix m n ℝ, matrixNorm (A + B) ≤ matrixNorm A + matrixNorm B)

/- For Chapter01 Definition 1.2.2 (1), a map `matrixNorm : Matrix m n ℝ → ℝ` is a matrix norm if it
is nonnegative, vanishes exactly at `0`, is absolutely homogeneous, and satisfies the triangle
inequality. -/
#check (@_root_.IsMatrixNorm : ∀ {m n : Type} [Fintype m] [Fintype n]
    (matrixNorm : Matrix m n ℝ → ℝ),
    Prop)

section

open scoped Matrix.Norms.Frobenius

/- The Frobenius norm on `Matrix m n ℝ` is a matrix norm. -/
#check (@_root_.instIsMatrixNormFrobenius : ∀ {m n : Type} [Fintype m] [Fintype n],
    IsMatrixNorm (fun A : Matrix m n ℝ ↦ ‖A‖))

end

/- Auxiliary raw supremum formula for the subordinate matrix norm attached to vector norms on
`ℝ^n` and `ℝ^m`; the source-facing statements below impose the `IsVectorNorm` assumptions. -/
#check (@_root_.inducedMatrixNorm : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ),
    Matrix (Fin m) (Fin n) ℝ → ℝ)

/- For Chapter01 Definition 1.2.2 (2), the subordinate matrix norm attached to vector norms on
`ℝ^n` and `ℝ^m` is the supremum of the matrix-to-vector norm ratio over nonzero vectors. -/
#check (@_root_.inducedMatrixNorm_eq_sSup_ratio : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ),
    inducedMatrixNorm domainNorm codomainNorm A =
      sSup {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = codomainNorm (A *ᵥ x) / domainNorm x})

/- Helper for Chapter01 Definition 1.2.2: matrix-vector multiplication is bounded by some global
constant for any pair of vector norms on finite-dimensional coordinate spaces. -/
#check (@_root_.Matrix.exists_mulVec_norm_bound : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [hDomain : IsVectorNorm domainNorm] [hCodomain : IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, codomainNorm (A *ᵥ x) ≤ C * domainNorm x)

/- Helper for Chapter01 Definition 1.2.2: every nonzero matrix-vector norm ratio is bounded above
by the induced matrix norm defined as the supremum of those ratios. -/
#check (@_root_.Matrix.ratio_le_inducedMatrixNorm : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ≠ 0),
    codomainNorm (A *ᵥ x) / domainNorm x ≤ inducedMatrixNorm domainNorm codomainNorm A)

/- Helper for Chapter01 Definition 1.2.2: any global pointwise matrix-vector bound controls the
induced matrix norm obtained from the raw supremum formula. -/
#check (@_root_.Matrix.inducedMatrixNorm_le_of_mulVec_bound : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hMulVec : ∀ x : Fin n → ℝ, codomainNorm (A *ᵥ x) ≤ C * domainNorm x),
    inducedMatrixNorm domainNorm codomainNorm A ≤ C)

/- Helper for Chapter01 Definition 1.2.2: the raw supremum defining the induced matrix norm is
nonnegative because every matrix-vector ratio in the defining set is nonnegative. -/
#check (@_root_.Matrix.inducedMatrixNorm_nonneg : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ),
    0 ≤ inducedMatrixNorm domainNorm codomainNorm A)

/- An induced matrix norm coming from vector norms is again a matrix norm. -/
#check (@_root_.inducedMatrixNorm_isMatrixNorm : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm],
    IsMatrixNorm (inducedMatrixNorm domainNorm codomainNorm))

/- For Chapter01 Definition 1.2.2 (3), the identity matrix has induced norm `1` with respect to a
vector norm. -/
#check (@_root_.inducedMatrixNorm_one : ∀ {n : ℕ}
    [Nonempty (Fin n)] (vectorNorm : (Fin n → ℝ) → ℝ) [IsVectorNorm vectorNorm],
    inducedMatrixNorm vectorNorm vectorNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1)

/- For Chapter01 Definition 1.2.2 (4), a subordinate matrix norm is consistent with the
corresponding vector norms. -/
#check (@_root_.Matrix.inducedMatrixNorm_mulVec_le : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
    codomainNorm (A *ᵥ x) ≤ inducedMatrixNorm domainNorm codomainNorm A * domainNorm x)

/- The induced `ℓ^p` matrix norm associated to the `ℓ^p` vector norms on `ℝ^n` and `ℝ^m`. -/
#check (@_root_.lpMatrixNorm : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)],
    Matrix (Fin m) (Fin n) ℝ → ℝ)

/- The set of values `‖A *ᵥ x‖ₚ` obtained from unit `ℓ^p` vectors. -/
#check (@_root_.Matrix.lpMatrixNormUnitSphereValues : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    Set ℝ)

/- Membership in `lpMatrixNormUnitSphereValues` unfolds to a unit `ℓ^p` vector witness. -/
#check (@_root_.Matrix.mem_lpMatrixNormUnitSphereValues : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ),
    r ∈ lpMatrixNormUnitSphereValues p A ↔
      ∃ x : Fin n → ℝ, lpNorm p x = 1 ∧ r = lpNorm p (A *ᵥ x))

/- For Chapter01 Definition 1.2.2 (5), the induced `ℓ^p` matrix norm is the supremum of the `ℓ^p`
ratio over nonzero vectors. -/
#check (@_root_.Matrix.lpMatrixNorm_eq_sup_ratio : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm p A =
      sSup {r | ∃ x : Fin n → ℝ, x ≠ 0 ∧
        r = lpNorm p (A *ᵥ x) / lpNorm p x})

/- Helper for Chapter01 Definition 1.2.2: the unit-sphere value set of `‖A x‖ₚ` is compact after
installing `lpNorm p` as the wrapped ambient norm. -/
#check (@_root_.Matrix.isCompact_lpMatrixNormUnitSphereValues : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    IsCompact (lpMatrixNormUnitSphereValues p A))

/- Helper for Chapter01 Definition 1.2.2: the raw supremum definition of the induced `ℓ^p`
matrix norm is exactly the supremum of the unit-sphere value set. -/
#check (@_root_.Matrix.lpMatrixNorm_eq_sSup_unitSphereValues : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm p A = sSup (lpMatrixNormUnitSphereValues p A))

/- For Chapter01 Definition 1.2.2 (6), the induced `ℓ^p` matrix norm is the greatest value of
`‖A *ᵥ x‖ₚ` on the unit `ℓ^p` sphere. -/
#check (@_root_.Matrix.isGreatest_lpMatrixNormUnitSphereValues : ∀ {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    IsGreatest (lpMatrixNormUnitSphereValues p A) (lpMatrixNorm p A))

/- A unit `ℓ^p` vector minimizing `‖A x‖ₚ` over the unit `ℓ^p` sphere. -/
#check (@_root_.Matrix.IsLpUnitSphereMinimizer : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    Prop)

/- Unfolding formula for `IsLpUnitSphereMinimizer`. -/
#check (@_root_.Matrix.isLpUnitSphereMinimizer_iff : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    IsLpUnitSphereMinimizer p A x ↔
      lpNorm p x = 1 ∧
        ∀ y : Fin n → ℝ, lpNorm p y = 1 → lpNorm p (A *ᵥ x) ≤ lpNorm p (A *ᵥ y))

/- An `ℓ^p` unit-sphere minimizer whose minimum value realizes the inverse induced norm. -/
#check (@_root_.Matrix.IsLpMatrixNormInverseWitness : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    Prop)

/- Unfolding formula for `IsLpMatrixNormInverseWitness`. -/
#check (@_root_.Matrix.isLpMatrixNormInverseWitness_iff : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    IsLpMatrixNormInverseWitness p A x ↔
      IsLpUnitSphereMinimizer p A x ∧
        lpMatrixNorm p A⁻¹ = 1 / lpNorm p (A *ᵥ x))

/- Helper for Chapter01 Definition 1.2.2: an invertible square matrix attains a strictly positive
minimum of `‖A x‖ₚ` on the unit `ℓ^p` sphere. -/
#check (@_root_.Matrix.exists_isLpUnitSphereMinimizer_of_isUnit : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A),
    ∃ x : Fin n → ℝ, IsLpUnitSphereMinimizer p A x ∧ 0 < lpNorm p (A *ᵥ x))

/- For Chapter01 Definition 1.2.2 (7), for an invertible square matrix, the minimum value of
`‖A x‖ₚ` on the unit `ℓ^p` sphere has reciprocal equal to the inverse `ℓ^p` matrix norm. -/
#check (@_root_.Matrix.lpMatrixNorm_inv_eq_inv_min_ratio : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A),
    ∃ μ : ℝ, IsLeast (lpMatrixNormUnitSphereValues p A) μ ∧
      lpMatrixNorm p A⁻¹ = 1 / μ)

/- For Chapter01 Definition 1.2.2 (8), the induced `ℓ^1` matrix norm is the maximum column-sum
norm. -/
#check (@_root_.Matrix.l1MatrixNorm_eq_max_columnSum : ∀ {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm (1 : ENNReal) A =
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|))

section

open scoped Matrix.Norms.Operator

/- Helper for Chapter01 Definition 1.2.2: mathlib's `ℓ^∞` operator norm is the textbook maximum
row-sum formula written over `ℝ`. -/
#check (@_root_.Matrix.linfty_opNorm_eq_max_row_sum : ∀ {m n : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|))

/- Helper for Chapter01 Definition 1.2.2: the induced `ℓ^∞` matrix norm agrees with mathlib's
operator norm in `Matrix.Norms.Operator` scope. -/
#check (@_root_.Matrix.linftyMatrixNorm_eq_operatorNorm : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm (⊤ : ENNReal) A = ‖A‖)

/- For Chapter01 Definition 1.2.2 (9), the induced `ℓ^∞` matrix norm is the maximum row-sum
norm. -/
#check (@_root_.Matrix.linftyMatrixNorm_eq_max_rowSum : ∀ {m n : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm (⊤ : ENNReal) A =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|))

end

section

open scoped Matrix.Norms.L2Operator

/- The induced `ℓ^2` matrix norm agrees with the spectral operator norm. -/
#check (@_root_.l2MatrixNorm_eq_l2OperatorNorm : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm (2 : ENNReal) A = ‖A‖)

/- A largest eigenvalue witness for the `ℓ^2` induced matrix norm formula of `A`. -/
#check (@_root_.Matrix.IsL2MatrixNormMaxEigenvalueWitness : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ),
    Prop)

/- Unfolding formula for `IsL2MatrixNormMaxEigenvalueWitness`. -/
#check (@_root_.Matrix.isL2MatrixNormMaxEigenvalueWitness_iff : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ),
    IsL2MatrixNormMaxEigenvalueWitness A μ ↔
      IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧
        lpMatrixNorm (2 : ENNReal) A = Real.sqrt μ)

/- Helper for Chapter01 Definition 1.2.2: the first ordered eigenvalue of `Aᵀ * A` is a greatest
real root of the characteristic polynomial, and it is nonnegative. -/
#check (@_root_.Matrix.exists_greatest_root_transpose_mul_self : ∀ {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧ 0 ≤ μ)

/- Helper for Chapter01 Definition 1.2.2: unitary conjugation preserves the `ℓ²` operator norm
of a real square matrix. -/
#check (@_root_.Matrix.l2_opNorm_star_mul_mul_unitary : ∀ {n : ℕ} [Nonempty (Fin n)]
    (U : Matrix.unitaryGroup (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B * U‖ = ‖B‖)

/- Helper for Chapter01 Definition 1.2.2: `Aᵀ * A` has a greatest real charpoly root, and that
greatest root is exactly the `ℓ²` operator norm of `Aᵀ * A`. -/
#check (@_root_.Matrix.exists_greatest_root_eq_l2_opNorm_transpose_mul_self : ∀ {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧ ‖Aᵀ * A‖ = μ)

/- Chapter01 Definition 1.2.2 (10): for rectangular `A`, there is a greatest real root of
`(Aᵀ * A).charpoly` whose square root equals the induced `ℓ^2` matrix norm. -/
#check (@_root_.Matrix.l2MatrixNorm_eq_sqrt_maxEigenvalue_transpose_mul : ∀ {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ),
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧
      lpMatrixNorm (2 : ENNReal) A = Real.sqrt μ)

end

/- For Chapter01 Definition 1.2.2 (11), a pair of vector norms and a matrix norm are consistent
when
matrix-vector multiplication is bounded by their product. -/
#check (@_root_.MatrixNormConsistent : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    (matrixNorm : Matrix (Fin m) (Fin n) ℝ → ℝ),
    Prop)

/- Expands the consistency condition for vector norms and a matrix norm. -/
#check (@_root_.matrixNormConsistent_iff : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    (matrixNorm : Matrix (Fin m) (Fin n) ℝ → ℝ),
    MatrixNormConsistent domainNorm codomainNorm matrixNorm ↔
      ∀ A x, codomainNorm (A *ᵥ x) ≤ matrixNorm A * domainNorm x)

/- The induced matrix norm yields a consistent pair of vector and matrix norms. -/
#check (@_root_.Matrix.inducedMatrixNorm_consistent : ∀ {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [IsVectorNorm domainNorm] [IsVectorNorm codomainNorm],
    MatrixNormConsistent domainNorm codomainNorm
      (inducedMatrixNorm domainNorm codomainNorm))

/- For Chapter01 Definition 1.2.2 (12), a square matrix norm is submultiplicative when it
satisfies
`‖A B‖ ≤ ‖A‖ ‖B‖`. -/
#check (@_root_.MatrixNormSubmultiplicative : ∀ {n : Type} [Fintype n]
    (matrixNorm : Matrix n n ℝ → ℝ),
    Prop)

/- Expands submultiplicativity for a square matrix norm. -/
#check (@_root_.matrixNormSubmultiplicative_iff : ∀ {n : Type} [Fintype n]
    (matrixNorm : Matrix n n ℝ → ℝ),
    MatrixNormSubmultiplicative matrixNorm ↔
      ∀ A B : Matrix n n ℝ, matrixNorm (A * B) ≤ matrixNorm A * matrixNorm B)

/- Every square induced matrix norm is
submultiplicative. -/
#check (@_root_.Matrix.inducedMatrixNorm_isSubmultiplicative : ∀ {n : ℕ}
    (vectorNorm : (Fin n → ℝ) → ℝ) [IsVectorNorm vectorNorm],
    MatrixNormSubmultiplicative
      (inducedMatrixNorm vectorNorm vectorNorm))

/- For Chapter01 Definition 1.2.2 (13), every square induced `ℓ^p` matrix norm is
submultiplicative. -/
#check (@_root_.lpMatrixNorm_isSubmultiplicative : ∀ {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)],
    MatrixNormSubmultiplicative
      (lpMatrixNorm p : Matrix (Fin n) (Fin n) ℝ → ℝ))

/- For Chapter01 Definition 1.2.2 (14), a matrix norm is left orthogonally invariant when left
multiplication by a real orthogonal matrix preserves its value. -/
#check (@_root_.Matrix.IsLeftOrthogonallyInvariantMatrixNorm : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq m]
    (matrixNorm : Matrix m n ℝ → ℝ),
    Prop)

/- Expands left orthogonal invariance for a matrix norm. -/
#check (@_root_.Matrix.isLeftOrthogonallyInvariantMatrixNorm_iff : ∀ {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] (matrixNorm : Matrix m n ℝ → ℝ),
    IsLeftOrthogonallyInvariantMatrixNorm matrixNorm ↔
      ∀ (U : Matrix m m ℝ), U ∈ Matrix.orthogonalGroup m ℝ →
        ∀ A : Matrix m n ℝ, matrixNorm (U * A) = matrixNorm A)

/- The induced `ℓ^∞` matrix norm is consistent with the `ℓ^∞` vector norm. -/
#check (@_root_.Matrix.linftyOperatorMatrixNorm_consistent : ∀ {m n : ℕ},
    MatrixNormConsistent
      (‖·‖∞ : (Fin n → ℝ) → ℝ)
      (‖·‖∞ : (Fin m → ℝ) → ℝ)
      (lpMatrixNorm (⊤ : ENNReal) : Matrix (Fin m) (Fin n) ℝ → ℝ))

/- The induced `ℓ₂` matrix norm is consistent with the `ℓ₂` vector norm. -/
#check (@_root_.Matrix.l2OperatorMatrixNorm_consistent : ∀ {m n : ℕ},
    MatrixNormConsistent
      (‖·‖₂ : (Fin n → ℝ) → ℝ)
      (‖·‖₂ : (Fin m → ℝ) → ℝ)
      (lpMatrixNorm (2 : ENNReal) : Matrix (Fin m) (Fin n) ℝ → ℝ))

/- The induced `ℓ₂` matrix norm bounds `ℓ₂` matrix-vector multiplication. -/
#check (@_root_.Matrix.l2OperatorMatrixNorm_mulVec_le : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ),
    ‖A *ᵥ x‖₂ ≤
      lpMatrixNorm (2 : ENNReal) A * ‖x‖₂)

/- The induced `ℓ₂` matrix norm is submultiplicative on compatible products. -/
#check (@_root_.Matrix.l2OperatorMatrixNorm_submultiplicative : ∀ {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ),
    lpMatrixNorm (2 : ENNReal) (A * B) ≤
      lpMatrixNorm (2 : ENNReal) A * lpMatrixNorm (2 : ENNReal) B)

section

variable {n : ℕ}

/- The induced `ℓ₂` matrix norm is a submultiplicative matrix norm on square matrices. -/
#check (_root_.lpMatrixNorm_isSubmultiplicative (n := n) 2 :
    MatrixNormSubmultiplicative
      (lpMatrixNorm (2 : ENNReal) : Matrix (Fin n) (Fin n) ℝ → ℝ))

end

/- For Chapter01 Definition 1.2.2 (15), the induced `ℓ₂` matrix norm is left orthogonally
invariant. -/
#check (@_root_.Matrix.l2OperatorMatrixNorm_isLeftOrthogonallyInvariant : ∀ {m n : ℕ},
    IsLeftOrthogonallyInvariantMatrixNorm
      (lpMatrixNorm (2 : ENNReal) : Matrix (Fin m) (Fin n) ℝ → ℝ))

section

open scoped Matrix.Norms.Frobenius

/- For Chapter01 Definition 1.2.2 (16), the Frobenius norm is the square root of the sum of the
squared entrywise absolute values. -/
#check (@_root_.Matrix.frobenius_norm_eq_sqrt_sum_abs_sq : ∀ {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ),
    ‖A‖ = Real.sqrt (∑ i, ∑ j, |A i j| ^ (2 : ℕ)))

/- For Chapter01 Definition 1.2.2 (17), the Frobenius norm is the square root of `tr (Aᵀ A)`. -/
#check (@_root_.frobenius_norm_eq_sqrt_trace_transpose_mul : ∀ {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ),
    ‖A‖ = Real.sqrt (Matrix.trace (Aᵀ * A)))

section

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]

/- The Frobenius norm is submultiplicative on compatible matrix products. -/
#check (_root_.Matrix.frobenius_norm_mul :
    ∀ (A : Matrix l m ℝ) (B : Matrix m n ℝ), ‖A * B‖ ≤ ‖A‖ * ‖B‖)

end

/- The Frobenius norm is a submultiplicative matrix norm on square matrices. -/
#check (@_root_.Matrix.frobeniusMatrixNorm_isSubmultiplicative : ∀ {n : Type} [Fintype n],
    MatrixNormSubmultiplicative (fun A : Matrix n n ℝ ↦ ‖A‖))

/- Helper for Chapter01 Definition 1.2.2: the Frobenius norm is the square root of the sum of
the squared Euclidean column norms. -/
#check (@_root_.Matrix.frobenius_norm_eq_sqrt_sum_col_l2_sq : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ),
    ‖A‖ = Real.sqrt (∑ j : Fin n, ‖A.col j‖₂ ^ 2))

/- Helper for Chapter01 Definition 1.2.2: the Frobenius norm square is the sum of the squared
Euclidean column norms. -/
#check (@_root_.Matrix.frobenius_norm_sq_eq_sum_col_l2_sq : ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ),
    ‖A‖ ^ 2 = ∑ j : Fin n, ‖A.col j‖₂ ^ 2)

/- Helper for Chapter01 Definition 1.2.2: the Frobenius norm of `A * B` is controlled by the
spectral norm of `A` and the Frobenius norm of `B`. -/
#check (@_root_.Matrix.frobenius_norm_mul_le_l2_left : ∀ {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ),
    ‖A * B‖ ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖)

/- For Chapter01 Definition 1.2.2 (18), the Frobenius norm satisfies the mixed spectral/Frobenius
estimate `‖A B‖_F ≤ min {‖A‖₂ ‖B‖_F, ‖A‖_F ‖B‖₂}`. -/
#check (@_root_.Matrix.frobenius_norm_mul_le_min_l2 : ∀ {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ),
    ‖A * B‖ ≤
      min (lpMatrixNorm (2 : ENNReal) A * ‖B‖) (‖A‖ * lpMatrixNorm (2 : ENNReal) B))

/- For Chapter01 Definition 1.2.2 (19), the Frobenius norm is left orthogonally invariant. -/
#check (@_root_.Matrix.frobeniusMatrixNorm_isLeftOrthogonallyInvariant : ∀ {m n : Type}
    [Fintype m] [Fintype n] [DecidableEq m],
    IsLeftOrthogonallyInvariantMatrixNorm (fun A : Matrix m n ℝ ↦ ‖A‖))

/- For Chapter01 Definition 1.2.2 (20), the weighted Frobenius norm associated to a symmetric
positive definite square matrix `M` is `A ↦ ‖M * A * M‖`. -/
#check (@_root_.weightedFrobeniusNorm : ∀ {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ),
    Matrix (Fin n) (Fin n) ℝ → ℝ)

/- The weighted Frobenius norm is `‖M A M‖_F`. -/
#check (@_root_.weightedFrobeniusNorm_eq : ∀ {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    weightedFrobeniusNorm M A = ‖M * A * M‖)

/- A positive definite weight defines a matrix norm through the weighted
Frobenius norm. -/
#check (@_root_.Matrix.weightedFrobeniusNorm_isMatrixNorm_of_posDef : ∀ {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hPosDef : M.PosDef),
    IsMatrixNorm (weightedFrobeniusNorm M))

end

section

open scoped Matrix.Norms.L2Operator

/- For Chapter01 Definition 1.2.2 (21), the weighted `ℓ₂` matrix norm associated to a symmetric
positive definite square matrix `M` is `A ↦ ‖M * A * M‖₂`. -/
#check (@_root_.Matrix.weightedL2MatrixNorm : ∀ {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ),
    Matrix (Fin n) (Fin n) ℝ → ℝ)

/- The weighted `ℓ₂` matrix norm is `‖M A M‖₂`. -/
#check (@_root_.Matrix.weightedL2MatrixNorm_eq : ∀ {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    weightedL2MatrixNorm M A = ‖M * A * M‖)

/- A positive definite weight defines a matrix norm through the weighted `ℓ₂` norm. -/
#check (@_root_.Matrix.weightedL2MatrixNorm_isMatrixNorm_of_posDef : ∀ {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hPosDef : M.PosDef),
    IsMatrixNorm (weightedL2MatrixNorm M))

end

/- The vector norm obtained by precomposing a vector norm with a change-of-basis matrix `P`. -/
#check (@_root_.Matrix.changeOfBasisVectorNorm : ∀ {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (vectorNorm : (Fin n → ℝ) → ℝ),
    (Fin n → ℝ) → ℝ)

/- `changeOfBasisVectorNorm` is given by the formula `x ↦ ‖P x‖`. -/
#check (@_root_.Matrix.changeOfBasisVectorNorm_apply : ∀ {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (vectorNorm : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
    changeOfBasisVectorNorm P vectorNorm x = vectorNorm (P *ᵥ x))

/- For Chapter01 Definition 1.2.2 (22), under a nonsingular change of basis, the induced matrix
norm
becomes the conjugated norm `‖P A P⁻¹‖`. -/
#check (@_root_.Matrix.inducedMatrixNorm_changeOfBasis_eq : ∀ {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P)
    (vectorNorm : (Fin n → ℝ) → ℝ) [IsVectorNorm vectorNorm]
    (A : Matrix (Fin n) (Fin n) ℝ),
    inducedMatrixNorm (changeOfBasisVectorNorm P vectorNorm)
        (changeOfBasisVectorNorm P vectorNorm) A =
      inducedMatrixNorm vectorNorm vectorNorm (P * A * P⁻¹))

section

variable {n : Type} [Fintype n]

/- Chapter01 Definition 1.2.2 (23): the trace is the sum of the diagonal entries. -/
#check (_root_.Matrix.trace : Matrix n n ℝ → ℝ)

/- The trace is additive on square real matrices. -/
#check (_root_.Matrix.trace_add : ∀ (A B : Matrix n n ℝ),
  Matrix.trace (A + B) = Matrix.trace A + Matrix.trace B)

/- Chapter01 Definition 1.2.2 (24): the trace is a linear map. -/
#check (_root_.Matrix.traceLinearMap n ℝ ℝ : Matrix n n ℝ →ₗ[ℝ] ℝ)

/- Chapter01 Definition 1.2.2 (25): the trace is invariant under transpose. -/
#check (_root_.Matrix.trace_transpose : ∀ (A : Matrix n n ℝ),
  Matrix.trace Aᵀ = Matrix.trace A)

/- Chapter01 Definition 1.2.2 (26): the trace satisfies the cyclic identity
`tr (A B) = tr (B A)`. -/
#check (_root_.Matrix.trace_mul_comm : ∀ (A B : Matrix n n ℝ),
  Matrix.trace (A * B) = Matrix.trace (B * A))

end

/- For Chapter01 Definition 1.2.2 (27), after complexification, the trace equals the sum of the
eigenvalues counted with multiplicity. -/
#check (@_root_.Matrix.trace_ofReal_eq_sum_roots_charpoly_map : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ),
    ((Matrix.trace A : ℝ) : ℂ) =
      (A.map (algebraMap ℝ ℂ)).charpoly.roots.sum)
