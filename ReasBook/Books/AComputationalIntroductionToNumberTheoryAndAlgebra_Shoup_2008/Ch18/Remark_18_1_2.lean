/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_1_3

/-!
# Remark 18.1.2 (Shoup, §18.1): determining the recurrence coefficients

Shoup fixes a field `F`, an `F`-vector space `V`, and a linearly generated sequence
`Ψ : ℕ → V`. The remark poses the problem of determining the coefficients of a recurrence
relation satisfied by `Ψ`, given only a sufficiently long initial segment of `Ψ`.

The remark asserts no theorem: it states neither an algorithm, nor an exact length bound for
the initial segment, nor a uniqueness statement for the coefficients. Accordingly this item
records the problem as a labeled comment and checks that the objects it names are already owned
by §18.1: the generating polynomial predicate `GeneratingPolynomial.IsGeneratingPolynomial`,
its sequence specialization `GeneratingPolynomial.IsGeneratingPolynomialOfSequence`, the shift
`GeneratingPolynomial.sequenceShift`, and the minimal polynomial
`Polynomial.annIdealGenerator F sequenceShift`. The recurrence predicate
`LinearlyGenerated.IsLinearlyGenerated` remains the underlying notion of §18.1.
-/

open Polynomial

namespace GeneratingPolynomial

/-
Remark 18.1.2 (Shoup, §18.1). Let `F` be a field, let `V` be an `F`-vector space, and let
`Ψ : ℕ → V` be a sequence. The general problem considered is this: how to determine the
coefficients `c : Fin k → F` defining a recurrence relation for `Ψ`, namely
`Ψ (k + i) = ∑ j : Fin k, c j • Ψ (j + i)` for all `i`, given a sufficiently long initial
segment of `Ψ`. The remark states no length bound on the initial segment and no reconstruction
algorithm; those are supplied later in the chapter (Algorithm 18.3.1). The objects involved are
the existing §18.1 owners checked below.
-/

section

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

#check (IsGeneratingPolynomial :
  ((ℕ → V) →ₗ[F] (ℕ → V)) → (ℕ → V) → F[X] → Prop)

#check (IsGeneratingPolynomialOfSequence :
  (Ψ : ℕ → V) → (g : F[X]) → Prop)

#check (sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V))

#check (Polynomial.annIdealGenerator F (sequenceShift : (ℕ → V) →ₗ[F] (ℕ → V)))

end

end GeneratingPolynomial
