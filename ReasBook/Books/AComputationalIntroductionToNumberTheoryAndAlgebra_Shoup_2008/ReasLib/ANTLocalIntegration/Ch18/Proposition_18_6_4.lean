/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_3_ScalarAction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Proposition_18_6_3
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Polynomial.Module.AEval

/-!
# Proposition 18.6.4 (Shoup, §18.6): the minimal polynomial of `τ ∈ L_F(V)` has degree `≤ ℓ²`

Source: let `V` be a finite-dimensional `F`-vector space of dimension `ℓ > 0` and
`τ ∈ L_F(V) = Module.End F V`. Since `L_F(V) ≃ₗ[F] F^(ℓ×ℓ)`, the algebra `L_F(V)` has
`F`-dimension `ℓ² = Module.finrank F (Module.End F V)`. Hence `1, τ, …, τ^(ℓ²)` are linearly
dependent, so the minimal polynomial `φ_τ = minpoly F τ` is non-zero with
`1 ≤ φ_τ.natDegree ≤ ℓ²`. The sharper bound `deg φ_τ ≤ ℓ` is proved later and is not claimed
here.

The isomorphism with matrices is not restated as a new declaration: it is mathlib's
`LinearMap.toMatrix` between `Module.End F V` and `Matrix (Fin ℓ) (Fin ℓ) F`, and the
dimension count is `Module.finrank_linearMap` / `Module.finrank_linearMap_self`.
-/

@[expose] public section

open Polynomial

namespace AnnihilatingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **Proposition 18.6.4**: if `V` has finite `F`-dimension `ℓ` with `ℓ > 0`, then the
minimal polynomial `φ_τ = minpoly F τ` of an endomorphism `τ ∈ L_F(V)` has degree at most
`ℓ²`. The bound follows from `dim_F L_F(V) = ℓ²` via `L_F(V) ≃ₗ[F] F^(ℓ×ℓ)`; the sharper
bound `deg φ_τ ≤ ℓ` is proved later and is not part of this statement. -/
theorem minpolyEnd_natDegree_le_sq (τ : Module.End F V)
    (hℓ : 0 < Module.finrank F V) :
    (minpoly F τ).natDegree ≤ (Module.finrank F V) ^ 2 :=
  sorry

/-- **Proposition 18.6.4 (1)**: if `V` has finite dimension `ℓ > 0`, the minimal polynomial
`φ_τ = minpoly F τ` of `τ ∈ L_F(V)` has degree at least `1`. -/
theorem minpolyEnd_natDegree_pos (τ : Module.End F V)
    (hℓ : 0 < Module.finrank F V) :
    0 < (minpoly F τ).natDegree :=
  sorry

/-- **Proposition 18.6.4 (2)**: if `V` has finite dimension `ℓ > 0`, the minimal polynomial
`φ_τ = minpoly F τ` of `τ ∈ L_F(V)` is non-zero. -/
theorem minpolyEnd_ne_zero (τ : Module.End F V)
    (hℓ : 0 < Module.finrank F V) :
    minpoly F τ ≠ 0 :=
  sorry

/-- **Proposition 18.6.4 (3)**: if `V` has finite dimension `ℓ > 0`, then there is a non-zero
polynomial `f ∈ F[X]` with `f(τ) = 0` and `deg f ≤ ℓ²`, witnessing the linear dependence among
`1, τ, …, τ^(ℓ²)` at the annihilator layer. -/
theorem exists_poly_aeval_eq_zero_natDegree_le_sq (τ : Module.End F V)
    (hℓ : 0 < Module.finrank F V) :
    ∃ f : F[X], f ≠ 0 ∧ aeval τ f = 0 ∧ f.natDegree ≤ (Module.finrank F V) ^ 2 :=
  sorry

/-- **Proposition 18.6.4 (4)**: if `V` has finite dimension `ℓ > 0`, then the `ℓ² + 1`
endomorphisms `1, τ, τ², …, τ^(ℓ²)` are linearly dependent over `F`. -/
theorem linearDependent_powers_end (τ : Module.End F V)
    (hℓ : 0 < Module.finrank F V) :
    ¬ LinearIndependent F (fun i : Fin ((Module.finrank F V) ^ 2 + 1) ↦ τ ^ (i : ℕ)) :=
  sorry

/-- **Proposition 18.6.4 (5)**: with the §18.6 scalar action `g ⊙ α = g(τ)(α)` of
Definition 18.6.3, there is a non-trivial linear dependence with `ℓ² + 1` terms among the
powers `1, τ, …, τ^(ℓ²)` acting on any vector `α ∈ V`. -/
theorem linearDependent_scalarAction_powers (τ : Module.End F V) (α : V)
    (hℓ : 0 < Module.finrank F V) :
    ∃ c : Fin ((Module.finrank F V) ^ 2 + 1) → F,
      c ≠ 0 ∧ ∑ i, c i • polynomialSmul τ ((X : F[X]) ^ (i : ℕ)) α = 0 :=
  sorry

-- Proposition 18.6.4, matrix rendering: for `ℓ = finrank F V > 0`, the endomorphism algebra
-- `L_F(V)` is linearly equivalent to the space of `ℓ × ℓ` matrices over `F`, via the matrix
-- of a linear map with respect to chosen bases.
/-- In coordinates, the endomorphism space has one entry per pair of basis vectors. -/
theorem endomorphism_matrix_space :
    Nonempty (Module.End F V ≃ₗ[F]
      Matrix (Fin (Module.finrank F V)) (Fin (Module.finrank F V)) F) ∧
      Module.finrank F (Module.End F V) = (Module.finrank F V) ^ 2 :=
  sorry

#check @LinearMap.toMatrix
-- Proposition 18.6.4, dimension count: `dim_F L_F(V) = ℓ²`.
#check @Module.finrank_linearMap
#check @Module.finrank_linearMap_self
-- Proposition 18.6.4, canonical bound behind the main theorem.
#check @minpoly.natDegree_le

end AnnihilatingPolynomial

end
