/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Proposition_16_7_1
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Definition 16.7.1: the multiplicity `ν_p` and factorization into monic irreducibles

For a field `F` and a monic irreducible polynomial `p`, the multiplicity `ν_p f` of a nonzero
polynomial `f = p^e g` with `p ∤ g` is the exponent `e`; this is the chapter's existing owner
`nu`. The factorization of `f` into monic irreducibles is mathlib's canonical multiset
`normalizedFactors f`, whose entries are exactly the monic irreducible factors of `f`, with
exponent their multiplicity. Since this product is monic, the source's full factorization
`f = c ∏_p p^(ν_p f)` carries the constant `c` as `C f.leadingCoeff`.
-/

open Polynomial UniqueFactorizationMonoid

public section

/-- Definition 16.7.1 (1): for nonzero `f`, the source factorization `f = c ∏_p p^(ν_p f)`
holds with constant `c = f.leadingCoeff`, the product being expressed by the canonical monic product
`(normalizedFactors f).prod`; this is the field-polynomial instance of mathlib's
`Polynomial.leadingCoeff_mul_prod_normalizedFactors`. -/
theorem leadingCoeff_mul_prod_eq_self {F : Type u} [Field F] [DecidableEq F]
    (f : Polynomial F) (hf : f ≠ 0) :
    C f.leadingCoeff * (normalizedFactors f).prod = f := sorry

/-- Definition 16.7.1 (2): for a monic irreducible polynomial `p`, if `f = p^e * g` with
`p ∤ g` and `f ≠ 0`, then `ν_p (p^e * g) = e`, where `ν_p` is the existing
chapter multiplicity `nu`. -/
theorem nu_of_monic_irreducible_factorization {F : Type u} [Field F]
    (p g : Polynomial F) (e : ℕ) (hp : p.Monic) (hirr : Irreducible p)
    (hpg : ¬ p ∣ g) (hf : p ^ e * g ≠ 0) : nu p (p ^ e * g) = (e : WithTop ℕ) := sorry

/-- Definition 16.7.1 (3): for nonzero `f`, `p` is a monic irreducible factor of `f` exactly when
`p` is an entry of the canonical factorization `normalizedFactors f`. -/
theorem mem_normalizedFactors_iff_irreducible_monic_dvd {F : Type u} [Field F] [DecidableEq F]
    (f p : Polynomial F) (hf : f ≠ 0) :
    p ∈ normalizedFactors f ↔ Irreducible p ∧ p.Monic ∧ p ∣ f := sorry

/-- Definition 16.7.1 (4): for nonzero `f` and a monic irreducible `p`, the multiplicity
`ν_p f` is the number of occurrences of `p` in the canonical monic irreducible factorization
`normalizedFactors f`. -/
theorem nu_eq_count_normalizedFactors {F : Type u} [Field F] [DecidableEq F]
    (f p : Polynomial F) (hf : f ≠ 0) (hp : p.Monic) (hirr : Irreducible p) :
    nu p f = (Multiset.count p (normalizedFactors f) : WithTop ℕ) := sorry

/-- Definition 16.7.1 (5): the finitely supported product over the monic irreducibles
`p ∈ (normalizedFactors f).toFinset`, each raised to its multiplicity, is the canonical
multiset product `(normalizedFactors f).prod`. -/
theorem prod_eq_finset_prod_count {F : Type u} [Field F] [DecidableEq F]
    (f : Polynomial F) (hf : f ≠ 0) :
    (normalizedFactors f).prod
      = ∏ p ∈ (normalizedFactors f).toFinset, p ^ Multiset.count p (normalizedFactors f) := sorry

end
