/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Matrix.RowIndependence
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Hankel data of a sequence (Shoup, §18.1, Exercise 18.1.3)

Let `F` be a field and `Ψ = {zᵢ}ᵢ : ℕ → F` a scalar sequence with minimal polynomial
`φ = ∑_{j ≤ m} cⱼ Xʲ`, `m > 0`, `c_m = 1`. Exercise 18.1.3 defines the `m × m` Hankel matrix
`A i j = z_{i+j}`, the right-hand row `w j = z_{m+j}`, and asserts that
`v = (-c₀, …, -c_{m-1})` is the unique row with `v A = w`.

This module owns the explicit source data as `hankelMatrix`, `negativeCoeffRow` and
`hankelLastRow`, and the reusable statements: the coefficient row solves `v A = w`, the actual
rows of `A` are linearly independent, row multiplication by `A` is injective, and any row solving
`x A = w` equals `v`. The source-facing label `Exercise 18.1.3` lives in
`Ch18/Exercise_18_1_3.lean`.
-/

public section

open Polynomial
open scoped GeneratingPolynomial

namespace GeneratingPolynomial

universe u

variable {F : Type u} [Field F]

/-- The Hankel matrix of the sequence `Ψ` of order `m`: the `m × m` matrix with entries
`(hankelMatrix Ψ m) i j = Ψ (i.val + j.val)`, the source's `A i j = z_{i+j}`. -/
noncomputable def hankelMatrix (Ψ : ℕ → F) (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  fun i j ↦ Ψ (i.val + j.val)

/-- Entry formula for the Hankel matrix: `(hankelMatrix Ψ m) i j = Ψ (i.val + j.val)`. -/
theorem hankelMatrix_apply (Ψ : ℕ → F) (m : ℕ) (i j : Fin m) :
    hankelMatrix Ψ m i j = Ψ (i.val + j.val) :=
  sorry

/-- The coefficient row `v = (-c₀, …, -c_{m-1})` attached to a polynomial `φ`: entry `j` is
`-φ.coeff j`. This is the source's proposed solution of `v A = w`. -/
noncomputable def negativeCoeffRow (φ : F[X]) (m : ℕ) : Fin m → F :=
  fun j ↦ -φ.coeff j.val

/-- Entry formula for the coefficient row: `negativeCoeffRow φ m j = -φ.coeff j.val`. -/
theorem negativeCoeffRow_apply (φ : F[X]) (m : ℕ) (j : Fin m) :
    negativeCoeffRow φ m j = -φ.coeff j.val :=
  sorry

/-- The source vector `w = (z_m, …, z_{2m-1})`: entry `j` is `Ψ (m + j.val)`. -/
noncomputable def hankelLastRow (Ψ : ℕ → F) (m : ℕ) : Fin m → F :=
  fun j ↦ Ψ (m + j.val)

/-- Entry formula for `w`: `hankelLastRow Ψ m j = Ψ (m + j.val)`. -/
theorem hankelLastRow_apply (Ψ : ℕ → F) (m : ℕ) (j : Fin m) :
    hankelLastRow Ψ m j = Ψ (m + j.val) :=
  sorry

/-- The coefficient row solves the source equation: if `φ` is the minimal polynomial of `Ψ` and
`m = φ.natDegree > 0`, then `(-c₀, …, -c_{m-1}) *ᵥ hankelMatrix Ψ m = hankelLastRow Ψ m`. -/
lemma negativeCoeffRow_solves_hankel {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree) :
    Matrix.vecMul (negativeCoeffRow φ m) (hankelMatrix Ψ m) = hankelLastRow Ψ m :=
  sorry

/-- The rows of the Hankel matrix `hankelMatrix Ψ m` form a linearly independent family: the
row-independence step of the Exercise 18.1.3 hint, obtained from the generating-polynomial
condition and the minimality of `φ.natDegree = m`. -/
lemma hankelMatrix_rows_linearIndependent {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree) :
    LinearIndependent F (fun i ↦ (hankelMatrix Ψ m).row i) :=
  sorry

/-- Row multiplication by the Hankel matrix is injective: the linear-map form of the row
independence of `hankelMatrix Ψ m`, via `Matrix.vecMulLinear_injective_iff`. -/
lemma hankelMatrix_vecMulLinear_injective {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree) :
    Function.Injective
      (fun (x : Fin m → F) ↦ Matrix.vecMul x (hankelMatrix Ψ m)) :=
  sorry

/-- Uniqueness of the source solution: any row `x` satisfying
`Matrix.vecMul x (hankelMatrix Ψ m) = hankelLastRow Ψ m` equals `negativeCoeffRow φ m`. -/
lemma eq_negativeCoeffRow_of_vecMul {Ψ : ℕ → F} {φ : F[X]} {m : ℕ}
    (hφ : IsMinimalPolynomial Ψ φ) (hm : 0 < m) (hmdeg : m = φ.natDegree)
    {x : Fin m → F} (hx : Matrix.vecMul x (hankelMatrix Ψ m) = hankelLastRow Ψ m) :
    x = negativeCoeffRow φ m :=
  sorry

end GeneratingPolynomial

end
