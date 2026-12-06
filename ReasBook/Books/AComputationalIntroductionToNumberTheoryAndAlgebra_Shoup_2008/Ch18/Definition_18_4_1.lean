/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Evaluation of a linear endomorphism (Shoup, §18.4)

For a field `F`, an `F`-vector space `V`, an `F`-linear endomorphism `τ : V →ₗ[F] V` and a
vector `α : V`, an "evaluation of `τ`" is the computation of `τ(α)`. It introduces no new
algebraic object: it is exactly the application of the linear map `τ` to the vector `α`.

The canonical mathlib owners of this operation are `DFunLike` application `τ α` (with
`τ : Module.End F V`), its equivalent `Module (Module.End F V) V` action spelling
`Module.End.smul_def : f • a = f a`, and, for the coordinate picture, the product of the
coordinate vector of `α` by the matrix of `τ` via `Matrix.toLin'` application.

The ambient assumptions are only `[Field F] [AddCommGroup V] [Module F V]`; no
finite-dimensionality or invertibility hypothesis belongs to the definition. This file is a
source-facing bridge that checks the canonical API and introduces no declarations.
-/

public section

universe u v

/-
Definition 18.4.1. An evaluation of the `F`-linear endomorphism `τ : V →ₗ[F] V` at the vector
`α : V` is the vector `τ α` obtained by applying `τ` to `α`.
-/
#check ((fun (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V] =>
  fun (τ : V →ₗ[F] V) (α : V) => τ α) : ∀ (F : Type u) (V : Type v) [Field F]
    [AddCommGroup V] [Module F V], (V →ₗ[F] V) → V → V)

/-! The `Module.End` action on `V` agrees with the application of the endomorphism. -/
#check Module.End.smul_def

/-! The matrix of an endomorphism determines the same operation through `Matrix.toLin'`. -/
#check Matrix.toLin'

end
