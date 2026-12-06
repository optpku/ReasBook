/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.FieldTheory.Fixed
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2

/-!
# The Frobenius conjugate product `φ = ∏ (X - σ^i α)`

For a field `E`, a field automorphism `σ` of `E` and an element `α : E`, the product
`frobeniusConjugatePolynomial σ α k = ∏_{i < k} (X - σ^[i] α)` has coefficients in `E` by
construction. When the `k`-th iterate of `σ` fixes `α`, the coefficients are fixed by
`σ ^ k` and belong to its fixed field. For positive `k` in this case, `σ` cyclically
permutes the factors and fixes all the coefficients. Specialized to the Frobenius automorphism of a finite field `E` over a finite field
`F`, this places the coefficients in the fixed field of the Frobenius, which is the
source's claim that they lie in `F`.
-/

public section

universe u v

open Polynomial

namespace Ch19.Remark_19_4_5

/-- The product `φ = ∏_{i = 0}^{k - 1} (X - σ^i α)` of the first `k` iterates of `α`
under the self-map `σ`, as a polynomial over `E`. -/
noncomputable def frobeniusConjugatePolynomial (E : Type v) [Field E] (σ : E → E)
    (α : E) (k : ℕ) : E[X] :=
  ∏ i : Fin k, (X - C (σ^[i] α))

/-- Unfolding `frobeniusConjugatePolynomial`: it is the product of the linear factors
`X - σ^i α` over `i < k`. -/
theorem frobeniusConjugatePolynomial_def (E : Type v) [Field E] (σ : E → E) (α : E)
    (k : ℕ) :
    frobeniusConjugatePolynomial E σ α k = ∏ i : Fin k, (X - C (σ^[i] α)) := by
  rw [frobeniusConjugatePolynomial]

/-- The conjugate product is monic: it is a product of monic linear factors. -/
theorem frobeniusConjugatePolynomial_monic (E : Type v) [Field E] (σ : E → E) (α : E)
    (k : ℕ) : (frobeniusConjugatePolynomial E σ α k).Monic := by
  rw [frobeniusConjugatePolynomial_def]
  exact monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (σ^[j.val] α))

/-- Every iterate `σ^i α`, for `i < k`, is a root of the conjugate product. -/
theorem frobeniusConjugatePolynomial_eval (E : Type v) [Field E] (σ : E → E) (α : E)
    (k : ℕ) (i : Fin k) :
    (frobeniusConjugatePolynomial E σ α k).eval (σ^[i] α) = 0 := by
  rw [frobeniusConjugatePolynomial_def, eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

/-- For a field automorphism `σ` of `E` over `F`, a point `α : E` and an exponent `k`
that is a positive multiple of the minimal period of `α`, every coefficient of
`φ = ∏_{i < k} (X - σ^[i] α)` is fixed by `σ`: the index shift sends each factor to
`X - σ^[i + 1] α`, which is again among the factors because `k` is a multiple of the
period of `α`. -/
theorem coeff_fixedBy (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (α : E) (k n : ℕ)
    (hper : Function.minimalPeriod (⇑σ) α ∣ k) (hk : 0 < k) :
    σ • (frobeniusConjugatePolynomial E (⇑σ) α k).coeff n =
      (frobeniusConjugatePolynomial E (⇑σ) α k).coeff n := sorry

/-- If the k-th iterate fixes α, every coefficient of `φ = ∏_{i < k} (X - σ^[i] α)` is fixed by `σ ^ k`:
each factor is fixed by the k-th iterate. -/
theorem coeff_fixedBy_pow (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (α : E) (k n : ℕ) (hperiod : (⇑σ)^[k] α = α) :
    (σ ^ k) • (frobeniusConjugatePolynomial E (⇑σ) α k).coeff n =
      (frobeniusConjugatePolynomial E (⇑σ) α k).coeff n := sorry

/-- If the k-th iterate fixes α, every coefficient of `φ = ∏_{i < k} (X - σ^[i] α)` lies in the fixed
field of `σ ^ k` in `E` over `F`. -/
theorem coeff_mem_fixedBy (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (α : E) (k n : ℕ) (hperiod : (⇑σ)^[k] α = α) :
    (frobeniusConjugatePolynomial E (⇑σ) α k).coeff n ∈
      FixedBy.intermediateField F E (σ ^ k) := sorry

/-- A coefficient of `φ = ∏_{i < k} (X - σ^[i] α)` is fixed by `σ` whenever `k` is a
positive multiple of the minimal period of `α`. -/
theorem coeff_mem_fixedBy_of_period_dvd (F : Type u) (E : Type v) [Field F] [Field E]
    [Algebra F E] (σ : E ≃ₐ[F] E) (α : E) (k n : ℕ)
    (hper : Function.minimalPeriod (⇑σ) α ∣ k) (hk : 0 < k) :
    (frobeniusConjugatePolynomial E (⇑σ) α k).coeff n ∈
      FixedBy.intermediateField F E σ := sorry

/-- Remark 19.4.5, the source's polynomial `φ` in the finite-field setting: `k` is the
minimal positive period of `α` under the perfect Frobenius automorphism of `E` over `F`. -/
noncomputable def sourceConjugatePolynomial (F : Type u) (E : Type v) [Field F] [Field E]
    [Algebra F E] [Fintype F] [Algebra.IsAlgebraic F E] (α : E) :
    E[X] :=
  frobeniusConjugatePolynomial E (⇑(Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv (F := F) (E := E))) α
    (Function.minimalPeriod (⇑(Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv (F := F) (E := E))) α)

/-- Unfold the source's conjugate product at the Frobenius period. -/
theorem sourceConjugatePolynomial_eq (F : Type u) (E : Type v) [Field F] [Field E]
    [Algebra F E] [Fintype F] [Algebra.IsAlgebraic F E] (α : E) :
    sourceConjugatePolynomial F E α =
      frobeniusConjugatePolynomial E
        (⇑(Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv (F := F) (E := E))) α
        (Function.minimalPeriod
          (⇑(Ch19.Remark_19_4_2.finiteFrobeniusAlgEquiv (F := F) (E := E))) α) := by
  rw [sourceConjugatePolynomial]

end Ch19.Remark_19_4_5

end
