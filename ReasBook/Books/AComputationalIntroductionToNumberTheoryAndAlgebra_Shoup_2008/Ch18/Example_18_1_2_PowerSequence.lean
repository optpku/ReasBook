/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing

/-!
# Power sequences in `F[X]/(f)` (Example 18.1.2)

For a field `F`, a polynomial `f : F[X]`, and an element `α` of the quotient `F[X]/(f)`, this
module defines the linear map `x ↦ α * x` and the concrete power sequence `Ψ i = α ^ i`.
-/

@[expose] public section

open Polynomial

namespace GeneratingPolynomial

universe u

variable {F : Type u} [Field F] {f : F[X]}

/-- The `F`-linear map `x ↦ α * x` of `E = F[X]/(f)`. -/
noncomputable def mulSpan (α : Polynomial F ⧸ Ideal.span {f}) :
    Polynomial F ⧸ Ideal.span {f} →ₗ[F] Polynomial F ⧸ Ideal.span {f} :=
  { toFun := fun x ↦ α * x
    map_add' := fun x y ↦ mul_add α x y
    map_smul' := fun c x ↦ mul_smul_comm c α x }

/-- The sequence `Ψ i = α ^ i` of powers of `α` in `E = F[X]/(f)`. -/
noncomputable abbrev powerSequence (α : Polynomial F ⧸ Ideal.span {f}) :
    ℕ → Polynomial F ⧸ Ideal.span {f} :=
  fun i ↦ α ^ i

/-- Companion of `powerSequence`: its `i`-th term is `α ^ i`. -/
theorem powerSequence_apply (α : Polynomial F ⧸ Ideal.span {f}) (i : ℕ) :
    powerSequence α i = α ^ i :=
  rfl

end GeneratingPolynomial

end
