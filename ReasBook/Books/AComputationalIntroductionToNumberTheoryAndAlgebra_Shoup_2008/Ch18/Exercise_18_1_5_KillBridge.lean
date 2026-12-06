/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_1_5_ShiftAction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Notation_18_1_1_Pairing
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

/-!
# Polynomials killing a sequence under the shift action (Shoup, §18.1, Exercise 18.1.5)

On the sequence space `V^{×∞}` carried by `PolynomialSequence.Shift`, clause (2) of Exercise
18.1.5 identifies the polynomials `g` with `g • Ψ = 0` and the generating polynomials for `Ψ` in
the sense of Definition 18.1.2, i.e. the source condition (18.1) `(Xⁱ g) ⋆ Ψ = 0` for all `i`.

This file states those bridges as atomic equivalences, all relative to the single canonical
`F[X]`-module instance on `PolynomialSequence.Shift F V` provided by `Module.AEval`.
-/

public section

open Polynomial Module
open scoped GeneratingPolynomial

namespace PolynomialSequence

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Exercise 18.1.5 (2). The `Shift` element `g • of Ψ` vanishes exactly when every shifted
coefficient pairing `(Xⁱ g) ⋆ Ψ` vanishes, i.e. when the source condition (18.1) holds for `g`
and `Ψ`. -/
theorem killed_iff_forall_star (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔
      ∀ i : ℕ, ((X : Polynomial F) ^ i * g) ⋆ Ψ = 0 :=
  sorry

/-- The degree-zero component of the source condition: `g • of Ψ = 0` implies `g ⋆ Ψ = 0`, and
conversely the vanishing of the pairing with `g` itself is reflected in the `0`-th component of
the action. -/
theorem killed_iff_star (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔ g ⋆ Ψ = 0 :=
  sorry

/-- The killed condition in the evaluation form of the annihilating ideal: `g • of Ψ = 0` is
equivalent to `(aeval σ (Xⁱ * g)) • Ψ = 0` for every `i`, where `σ` is the sequence shift. -/
theorem killed_iff_forall_aeval_smul_eq_zero (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔
      ∀ i : ℕ, (aeval (GeneratingPolynomial.sequenceShift :
        (ℕ → V) →ₗ[F] (ℕ → V)) ((X : Polynomial F) ^ i * g)) • Ψ = 0 :=
  sorry

/-- Exercise 18.1.5 (2), canonical form: `g` is a generating polynomial for the sequence carried
by `Ψ` if and only if `g` annihilates it under the `F[X]`-module structure on `Shift F V`. -/
theorem killed_iff_isGenerating (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔
      GeneratingPolynomial.IsGeneratingPolynomial
        (GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V)) Ψ g :=
  sorry

/-- Exercise 18.1.5 (2), chapter spelling: `g` annihilates the sequence under the shift action
exactly when it is a generating polynomial for `Ψ` in the sense of `G(Ψ)`. -/
theorem killed_iff_isGeneratingOfSequence (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔ GeneratingPolynomial.IsGeneratingPolynomialOfSequence Ψ g :=
  sorry

/-- The killed condition for the `Shift` carrier spelled through the identifying equivalence
`of`: `g • of Ψ = 0` holds exactly when `g` kills the underlying plain sequence condition
`(aeval σ g) • Ψ = 0`. -/
theorem killed_iff_aeval_smul_eq_zero (g : Polynomial F) (Ψ : ℕ → V) :
    (g • of Ψ : Shift F V) = 0 ↔
      (aeval (GeneratingPolynomial.sequenceShift :
        (ℕ → V) →ₗ[F] (ℕ → V)) g) • Ψ = 0 :=
  sorry

/-- Reverse direction of `killed_iff_isGenerating`: downstream users may move from the
generating-polynomial predicate of Definition 18.1.2 to vanishing of the `Shift` action. -/
theorem isGeneratingPolynomial_iff_killed_of (g : Polynomial F) (Ψ : ℕ → V) :
    GeneratingPolynomial.IsGeneratingPolynomial
        (GeneratingPolynomial.sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V)) Ψ g ↔
      (g • of Ψ : Shift F V) = 0 :=
  sorry

/-- Transport companion for `of`: two sequences give the same `Shift` element exactly when they
are equal. -/
theorem of_injective : Function.Injective (of (F := F) (V := V)) :=
  sorry

/-- Transport companion for `of`: the `Shift` elements `of Ψ` and `of Ψ'` coincide exactly when
the sequences `Ψ` and `Ψ'` coincide. -/
theorem of_eq_iff (Ψ Ψ' : ℕ → V) : (of Ψ : Shift F V) = of Ψ' ↔ Ψ = Ψ' :=
  sorry

end PolynomialSequence

end
