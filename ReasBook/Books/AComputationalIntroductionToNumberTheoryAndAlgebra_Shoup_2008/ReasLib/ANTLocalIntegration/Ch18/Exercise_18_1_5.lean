/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_5_ShiftAction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_5_KillBridge

/-!
# Exercise 18.1.5 (Shoup, §18.1)

Let `V` be a vector space over a field `F` and let `V^{×∞}` be the set of infinite sequences in
`V`. For `g ∈ F[X]` and `Ψ : ℕ → V` the source defines the scalar product
`g • Ψ = {((Xⁱ g) ⋆ Ψ)}ᵢ` componentwise. With this scalar product and componentwise addition,
`V^{×∞}` is an `F[X]`-module, and `g` is a generating polynomial for `Ψ` if and only if
`g • Ψ = 0`.

The module structure is the canonical `F[X]`-module `Module.AEval F (ℕ → V) σ` carried by the
type synonym `PolynomialSequence.Shift`, where `σ` is the shift `(σ Ψ) i = Ψ (i+1)`. Elements of
`V^{×∞}` are represented by `of Ψ`, the component formula `(g • of Ψ) i = (Xⁱ g) ⋆ Ψ` is
`smul_eq_star`, and the bridge of clause (2) is `killed_iff_isGenerating` (with the atomic
components `killed_iff_forall_star`, `killed_iff_star`, `killed_iff_isGeneratingOfSequence`) in
`Ch18/Exercise_18_1_5_KillBridge.lean`.
-/

public section

open Polynomial Module

namespace PolynomialSequence

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Exercise 18.1.5 (1). The sequence space `V^{×∞}` carrying the scalar product
`g • Ψ = {((Xⁱ g) ⋆ Ψ)}ᵢ` with componentwise addition has the structure of an `F[X]`-module;
addition is that of `ℕ → V` and the scalars act through the canonical instance on `Shift F V`. -/
theorem exercise_18_1_5_module
    (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V] :
    Nonempty (Module (Polynomial F) (Shift F V)) :=
  ⟨inferInstanceAs (Module (Polynomial F) (Shift F V))⟩

/-- Exercise 18.1.5 (1). Under the `F[X]`-module structure the `i`-th component of `g • of Ψ` is
exactly the coefficient pairing `(Xⁱ g) ⋆ Ψ`, as in the source's definition of the scalar
product. -/
theorem exercise_18_1_5_smul_formula (g : Polynomial F) (Ψ : ℕ → V) (i : ℕ) :
    ((g • of Ψ : Shift F V) : ℕ → V) i =
      GeneratingPolynomial.star ((X : Polynomial F) ^ i * g) Ψ :=
  smul_eq_star g Ψ i

/-- Exercise 18.1.5 (2). A polynomial `g ∈ F[X]` is a generating polynomial for `Ψ` if and only
if `g • of Ψ = 0`, where `of Ψ` is the `F[X]`-module element corresponding to the sequence `Ψ`. -/
theorem exercise_18_1_5_killed_iff (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔
      GeneratingPolynomial.IsGeneratingPolynomial
        (GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V)) Ψ g :=
  killed_iff_isGenerating g Ψ


end PolynomialSequence

/-! Canonical-reuse block: the `F[X]`-module of a sequence space with endomorphism `σ`, its
componentwise action `f • of m = of (aeval σ f • m)`, and the shift twist of the generator. -/
#check Module.AEval
#check Module.AEval.instModulePolynomial
#check Module.AEval.of_aeval_smul
#check Module.AEval.of_symm_smul
#check Module.AEval.X_smul_of
#check Module.AEval.X_pow_smul_of

end
