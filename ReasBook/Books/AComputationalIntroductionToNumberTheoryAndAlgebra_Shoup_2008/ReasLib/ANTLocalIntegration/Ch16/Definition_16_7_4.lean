/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Definition 16.7.4: pairwise relatively prime families of polynomials

The source (Section 16.3, "Unique factorization of polynomials") says that, as for integers in
§1.3, greatest common divisors and least common multiples generalize from two to any number of
polynomials, and defines a family `{gᵢ}ᵢ₌₁ᵏ` of polynomials over a field `F` to be *pairwise
relatively prime* when `gcd(gᵢ, gⱼ) = 1` for all indices `i ≠ j`.

The family-level predicate is `Polynomial.pairwiseRelPrime`, spelled in the canonical mathlib way
`Pairwise (IsRelPrime.onFun g)`. Its companion `Polynomial.pairwiseRelPrime_iff_gcd_eq_one`
recovers the source's literal gcd condition, and `Polynomial.pairwiseRelPrime_iff_coprime` bridges
to mathlib's ideal-theoretic `IsCoprime` notion. The two-to-many generalization of gcd and lcm is
already available as `Finset.gcd` and `Finset.lcm` and is not redefined here.
-/

public section

universe u v

namespace Polynomial

open scoped Function

/-- Definition 16.7.4: a family `g : ι → K[X]` of polynomials over a field `K` is pairwise
relatively prime when every two distinct members `g i` and `g j` (with `i ≠ j`) satisfy
`gcd (g i) (g j) = 1`. The predicate is spelled in the canonical mathlib way
`Pairwise (IsRelPrime.onFun g)`; the literal gcd form is recovered by
`Polynomial.pairwiseRelPrime_iff_gcd_eq_one`. -/
def pairwiseRelPrime {ι : Type u} {K : Type v} [Field K] (g : ι → Polynomial K) : Prop :=
  Pairwise (IsRelPrime.onFun g)

/-- Unfolding specification of `Polynomial.pairwiseRelPrime`: a family is pairwise relatively
prime exactly when `IsRelPrime (g i) (g j)` holds for all distinct indices `i ≠ j`. -/
theorem pairwiseRelPrime_iff {ι : Type u} {K : Type v} [Field K]
    (g : ι → Polynomial K) :
    pairwiseRelPrime g ↔ ∀ ⦃i j : ι⦄, i ≠ j → IsRelPrime (g i) (g j) := sorry

/-- Source-faithful gcd-clause bridge for `Polynomial.pairwiseRelPrime`: a family of polynomials
over a field is pairwise relatively prime exactly when `gcd (g i) (g j) = 1` for all `i ≠ j`. This
is the literal condition of Definition 16.7.4. Mathlib deliberately provides no `GCDMonoid R[X]`
instance (see `Content`) to avoid a data-instance diamond, so the
`gcd` here is taken with respect to a given `NormalizedGCDMonoid (Polynomial K)` structure, for
example the canonical `Polynomial.normalizedGcdMonoid` carried by the field `K`. -/
theorem pairwiseRelPrime_iff_gcd_eq_one {ι : Type u} {K : Type v} [Field K]
    [NG : NormalizedGCDMonoid (Polynomial K)] (g : ι → Polynomial K) :
    pairwiseRelPrime g ↔ ∀ ⦃i j : ι⦄, i ≠ j →
      @GCDMonoid.gcd (Polynomial K) _ NG.toGCDMonoid (g i) (g j) = 1 := sorry

/-- Constructor for `Polynomial.pairwiseRelPrime` from the pointwise relative-primality
condition. -/
theorem pairwiseRelPrime.of_pairwise {ι : Type u} {K : Type v} [Field K]
    {g : ι → Polynomial K} (h : ∀ ⦃i j : ι⦄, i ≠ j → IsRelPrime (g i) (g j)) :
    pairwiseRelPrime g := sorry

/-- Bridge from `Polynomial.pairwiseRelPrime` to mathlib's ideal-theoretic canonical notion:
over a field, relative primality of polynomials is equivalent to coprimality, so a family is
pairwise relatively prime exactly when it is pairwise `IsCoprime`. -/
theorem pairwiseRelPrime_iff_coprime {ι : Type u} {K : Type v} [Field K]
    (g : ι → Polynomial K) :
    pairwiseRelPrime g ↔ Pairwise (Function.onFun IsCoprime g) := sorry

/-- Transport of `Polynomial.pairwiseRelPrime` along a change of coefficient field: for a field
homomorphism `φ : K →+* L` and a family of polynomials over `K`, the images under
`Polynomial.map φ` in `L[X]` are pairwise relatively prime exactly when the original family is. -/
theorem pairwiseRelPrime_map {ι : Type u} {K L : Type v} [Field K] [Field L]
    (φ : K →+* L) {g : ι → Polynomial K} :
    pairwiseRelPrime (fun i ↦ (g i).map φ) ↔ pairwiseRelPrime g := sorry

/-- Canonical example: the family of distinct linear factors `X - C (s i)` is pairwise relatively
prime, generalizing mathlib's `pairwise_coprime_X_sub_C`. -/
theorem pairwiseRelPrime_X_sub_C {K : Type v} [Field K] {ι : Type u} {s : ι → K}
    (h : Function.Injective s) :
    pairwiseRelPrime (fun i ↦ (X - C (s i) : Polynomial K)) := sorry

end Polynomial

end
