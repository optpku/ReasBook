/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_3

/-!
# Example 7.6.11: the coefficient embedding `R → R[X]`

The map `ε₀ : R → R[X]` sending `c` to the polynomial with constant term `c` and all other
coefficients zero is mathlib's canonical ring homomorphism `Polynomial.C`. It is injective, so by
Definition 7.6.3 it is an embedding of `R` in `R[X]`; its image is the subring `Polynomial.C.range`
of `R[X]`, and the canonical range equivalence identifies `R` with that subring -- the source's
convention of viewing `R` as a subring of `R[X]`.

The map, its injectivity, its evaluation and coefficient behaviour, and its range are already
mathlib/project API, so the labeled entry records that canonical reuse and a thin bridge built on
Definition 7.6.3.
-/

@[expose] public section

universe u

namespace Ch7

/- Example 7.6.11. The map `ε₀ : R → R[X]` sending `c` to the polynomial with constant term `c`
and all other coefficients zero is `Polynomial.C`; it is an embedding (injective), its value at `0`
is `c`, its coefficients are zero away from degree `0`, and its image is the subring
`Polynomial.C.range` of `R[X]`, with range equivalence given by Definition 7.6.3. -/
#check @Polynomial.C
#check fun (R : Type u) [Semiring R] ↦ (Polynomial.C : R →+* Polynomial R)
#check @Polynomial.C_injective
#check @Polynomial.eval_C
#check @Polynomial.coeff_C_zero
#check @Polynomial.coeff_C_succ
#check fun (R : Type u) [Ring R] ↦ RingHom.range (Polynomial.C : R →+* Polynomial R)

/-- Example 7.6.11. The ring `R` is identified with the subring
`RingHom.range (Polynomial.C : R →+* R[X])` of `R[X]` through the canonical range equivalence of
Definition 7.6.3 applied to the coefficient embedding `Polynomial.C`; the range element attached
to `a : R` is literally `Polynomial.C a`. -/
theorem example_7_6_11_rangeEquiv_spec (R : Type u) [Ring R] (a : R) :
    (definition_7_6_3_rangeEquiv (Polynomial.C : R →+* Polynomial R) Polynomial.C_injective a :
      Polynomial R) = Polynomial.C a :=
  sorry

end Ch7
