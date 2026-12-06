/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# The `F[X]`-module of sequences with shift action (Shoup, §18.1, Exercise 18.1.5)

For a vector space `V` over a field `F`, Shoup defines the scalar product of `g ∈ F[X]` and
`Ψ : ℕ → V` by `g • Ψ = {((Xⁱ g) ⋆ Ψ)}ᵢ`, the `i`-th component being the coefficient pairing of
`Xⁱ g` with `Ψ`. This is the usual `F[X]`-module carried by `ℕ → V` through the shift
`σ Ψ = (i ↦ Ψ (i+1))`; the canonical mathlib owner of that structure is
`Module.AEval F (ℕ → V) σ`, a type synonym of `ℕ → V` avoiding any clash with the plain
`F`-module structure on the function type.

This file provides the carrier `Shift`, the constructor `of` from a plain sequence, the
componentwise action formula `smul_apply`/`smul_eq_star`, and the characterization of the
polynomials annihilating a sequence by vanishing of the shifted pairings.
-/

public section

open Polynomial Module

namespace PolynomialSequence

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- The source space `V^{×∞}` of infinite sequences in `V`, equipped with the `F[X]`-module
structure in which `X` acts by the shift `(σ Ψ) i = Ψ (i+1)`. It is mathlib's
`Module.AEval F (ℕ → V) σ` on the underlying function type, so the scalar `g : F[X]` acts by
the `F`-linear map `aeval σ g`. -/
abbrev Shift (F : Type u) (V : Type v) [Field F] [AddCommGroup V] [Module F V] : Type v :=
  Module.AEval F (ℕ → V)
    (GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V))

/-- The canonical `F`-linear equivalence `ℕ → V ≃ₗ[F] Shift F V` presenting `Shift F V` as a
type synonym of the sequence space; forgetting the `F[X]`-structure recovers the sequence. -/
noncomputable def ofEquiv : (ℕ → V) ≃ₗ[F] Shift F V :=
  Module.AEval.of F (ℕ → V) (GeneratingPolynomial.sequenceShift :
    (ℕ → V) →ₗ[F] (ℕ → V))

/-- Construction of a `Shift` element from a plain sequence, the source's identification of
`V^{×∞}` with the underlying set of the `F[X]`-module. -/
noncomputable def of (Ψ : ℕ → V) : Shift F V :=
  Module.AEval.of F (ℕ → V) (GeneratingPolynomial.sequenceShift :
    (ℕ → V) →ₗ[F] (ℕ → V)) Ψ

/-- **Exercise 18.1.5.** With componentwise addition the sequence space `V^{×∞}` is an
`F[X]`-module under the scalar product `g • Ψ = {((Xⁱ g) ⋆ Ψ)}ᵢ`. This is the canonical named
`Module (Polynomial F) (Shift F V)` instance inherited from `Module.AEval` at the shift
`GeneratingPolynomial.sequenceShift`; it is the unique inference path for polynomial scalars on
`Shift F V`. (Numbered 18.5 in the source text.) -/
noncomputable instance instModulePolynomial : Module (Polynomial F) (Shift F V) :=
  Module.AEval.instModulePolynomial
    (GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V))

/-- Unfolding companion for `of`: forgetting the `F[X]`-structure returns the original
sequence, `(of Ψ : ℕ → V) = Ψ`, where `↑` is the type-synonym coercion of `Module.AEval`. -/
theorem of_apply (Ψ : ℕ → V) :
    ((of Ψ : Shift F V) : ℕ → V) = Ψ :=
  sorry


/-- Componentwise formula for the `F[X]`-scalar action, in terms of the canonical evaluation
`aeval σ g` at the shift: `(g • of Ψ) i = aeval σ g Ψ i`. -/
theorem smul_apply (g : Polynomial F) (Ψ : ℕ → V) (i : ℕ) :
    ((g • of Ψ : Shift F V) : ℕ → V) i =
      (aeval (GeneratingPolynomial.sequenceShift :
        (ℕ → V) →ₗ[F] (ℕ → V)) g) Ψ i :=
  sorry

/-- The `F[X]`-scalar action in terms of the coefficient pairing, as a sequence identity: the
element `g • of Ψ` has underlying sequence `i ↦ (Xⁱ g) ⋆ Ψ`. -/
theorem smul_eq_star_sequence (g : Polynomial F) (Ψ : ℕ → V) :
    ((g • of Ψ : Shift F V) : ℕ → V) =
      fun i => GeneratingPolynomial.star ((X : Polynomial F) ^ i * g) Ψ :=
  sorry

/-- The source formula for polynomial scalar multiplication: the `i`-th component of `g • Ψ` is
the coefficient pairing `(Xⁱ g) ⋆ Ψ`. -/
theorem smul_eq_star (g : Polynomial F) (Ψ : ℕ → V) (i : ℕ) :
    ((g • of Ψ : Shift F V) : ℕ → V) i =
      GeneratingPolynomial.star ((X : Polynomial F) ^ i * g) Ψ :=
  congrFun (smul_eq_star_sequence g Ψ) i

/-- Shoup's condition (18.1), `(Xⁱ g) ⋆ Ψ = 0` for every `i ≥ 0`, characterizes the polynomials
annihilating the shifted sequence pairings: `(∀ i, (Xⁱ g) ⋆ Ψ = 0) ↔ (aeval σ g) • Ψ = 0`, where
`σ` is the shift. -/
theorem forall_star_eq_zero_iff_aeval_smul_eq_zero (g : Polynomial F) (Ψ : ℕ → V) :
    (∀ i : ℕ, GeneratingPolynomial.star ((X : Polynomial F) ^ i * g) Ψ = 0) ↔
      (aeval (GeneratingPolynomial.sequenceShift :
        (ℕ → V) →ₗ[F] (ℕ → V)) g) • Ψ = 0 :=
  sorry

/-- A polynomial kills the plain sequence `Ψ` under the `F[X]`-scalar action exactly when it is a
generating polynomial for `Ψ` in the source sense of condition (18.1). This is the plain-carrier
form; the `Shift`-carrier form of Exercise 18.1.5 (2) is `killed_iff_isGenerating`. -/
theorem isGeneratingPolynomial_iff_smul_eq_zero (g : Polynomial F) (Ψ : ℕ → V) :
    GeneratingPolynomial.IsGeneratingPolynomial
        (GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V)) Ψ g ↔
      (g • of Ψ : Shift F V) = 0 :=
  sorry


/-- The zero polynomial kills every sequence. -/
theorem zero_killed (Ψ : ℕ → V) : ((0 : Polynomial F) • of Ψ : Shift F V) = 0 :=
  sorry

/-- The sequence underlying the element `X • of Ψ`: it is the shifted sequence `i ↦ Ψ (i+1)`,
i.e. `σ Ψ` for the shift `σ`. -/
theorem X_smul_of (Ψ : ℕ → V) :
    ((X : Polynomial F) • of Ψ : Shift F V) =
      of ((GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V)) Ψ) :=
  sorry

end PolynomialSequence

end
