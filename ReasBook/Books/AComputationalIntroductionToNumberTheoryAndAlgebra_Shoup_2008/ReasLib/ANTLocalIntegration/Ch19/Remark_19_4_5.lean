/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_5_Polynomial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Example_19_4_1
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Remark 19.4.5: the coefficients of `φ` lie in `F`

With `α` and its conjugacy period `k = minimalPeriod σ α` as in Remark 19.4.4, where `σ` is
the Frobenius automorphism of `E` over `F`, the polynomial
`φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` has coefficients in `E` by construction, and in fact
they lie in `F`. The conjugate set is stable under `σ`, so `σ` permutes the factors of `φ`
and fixes its coefficients; the fixed subfield of the Frobenius in `E` is `F` itself, so
these coefficients are the images of elements of `F`.

The source's polynomial is the foundation `Ch19.Remark_19_4_5_Polynomial.lean`:
`frobeniusConjugatePolynomial E σ α k = ∏ i : Fin k, (X - C (σ^[i] α))`, and
`sourceConjugatePolynomial F E α` specializes its exponent to the minimal period.
-/

public section

universe u v

open Polynomial

namespace Ch19.Remark_19_4_5

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

/-- The fixed field of the Frobenius automorphism of `E` over `F` is `F` itself: the
coefficients of `φ` being fixed by the Frobenius means that they lie in `F`. -/
theorem frobeniusFixedField_eq [Fintype F] [Algebra.IsAlgebraic F E] [Finite E]
    :
    IntermediateField.fixedField
        (H := Subgroup.zpowers ((Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv (F := F) (E := E) :
          Gal(E/F)))) = ⊥ := by
  rw [Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv_eq]
  ext a
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_bot,
    ← Ch19.Theorem_19_2_4.frobenius_fixed_iff_mem_range]
  constructor
  · intro h
    exact h _ (Subgroup.mem_zpowers _)
  · intro h f hf
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have fixed : a ∈ MulAction.fixedBy E (FiniteField.frobeniusAlgEquivOfAlgebraic F E) := h
    exact MulAction.mem_fixedBy_zpow fixed i

private theorem sourceConjugatePolynomial_minpolyPeriod
    [Fintype F] [Algebra.IsAlgebraic F E] [Finite E] (α : E) :
    sourceConjugatePolynomial F E α = Ch19.Example_19_4_1.conjugatePolynomial F E α := by
  rw [sourceConjugatePolynomial_eq, Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv_eq,
    ← (Ch19.Theorem_19_4_1.minpoly_natDegree_eq_minimalPeriod (F := F) α).1]

/-- Remark 19.4.5. In the finite-field setting, every coefficient of
`φ = ∏_{i = 0}^{k - 1} (X - σ^i α)`, with `σ` the Frobenius automorphism of `E` over `F`
and `k` the minimal period of `α` under `σ`, lies in the subfield of `E` fixed by `σ`,
which is `F` itself. -/
theorem coeff_mem [Fintype F] [Algebra.IsAlgebraic F E] [Finite E]
    (α : E) (n : ℕ) :
    (sourceConjugatePolynomial F E α).coeff n ∈
      IntermediateField.fixedField
        (H := Subgroup.zpowers ((Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv (F := F) (E := E) :
          Gal(E/F)))) := by
  rw [frobeniusFixedField_eq, IntermediateField.mem_bot, sourceConjugatePolynomial_minpolyPeriod]
  exact Ch19.Example_19_4_1.coeff_mem_range_algebraMap α n

/-- The source wording "the coefficients lie in `F`", made explicit: every coefficient of
`φ` is the image under `algebraMap F E` of an element of `F`. -/
theorem coeff_mem_range [Fintype F] [Algebra.IsAlgebraic F E] [Finite E]
    (α : E) (n : ℕ) :
    (sourceConjugatePolynomial F E α).coeff n ∈ (algebraMap F E).range := by
  rw [sourceConjugatePolynomial_minpolyPeriod]
  exact Ch19.Example_19_4_1.coeff_mem_range_algebraMap α n

end Ch19.Remark_19_4_5

end
