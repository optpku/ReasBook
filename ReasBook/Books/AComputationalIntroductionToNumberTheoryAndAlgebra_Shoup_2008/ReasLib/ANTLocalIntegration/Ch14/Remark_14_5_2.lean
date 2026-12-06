/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# The identity matrix gives the identity map (Remark 14.5.2)

Shoup, §14.3: with `λ_A` the `R`-linear endomorphism `R^{1×n} → R^{1×n}`, `v ↦ vA`, of row
vectors (Definition 14.4.1, project owner `Matrix.vecMulLinearMap A`), evidently `λ_I` is the
identity map, where `I` is the `n × n` identity matrix `1 : Matrix n n R`.

Row vectors are the function space `n → R`, and `λ_A` is the right row action `v ᵥ* A`;
the pointwise identity is mathlib's `Matrix.vecMul_one`.
-/

public section

open Matrix

universe u

namespace Matrix

variable {n : Type u} {R : Type u} [CommSemiring R]

/-- Remark 14.5.2. The linear map `λ_I` corresponding to the `n × n` identity matrix `I` is the
identity endomorphism of the row-vector space `n → R`, i.e. `vecMulLinearMap 1 = LinearMap.id`. -/
theorem vecMulLinearMap_one [Fintype n] [DecidableEq n] :
    vecMulLinearMap (1 : Matrix n n R) = LinearMap.id :=
  sorry

/-- Companion value rule for Remark 14.5.2: the linear map `λ_I` corresponding to the identity
matrix fixes every row vector, i.e. `vecMulLinearMap 1 v = v` for `v : n → R`. -/
theorem vecMulLinearMap_one_apply [Fintype n] [DecidableEq n] (v : n → R) :
    vecMulLinearMap (1 : Matrix n n R) v = v :=
  sorry

end Matrix

end

-- Canonical reuse: the underlying value fact is mathlib's `Matrix.vecMul_one`, the unit law of
-- the right row action `v ᵥ* A`.
#check @Matrix.vecMul_one
