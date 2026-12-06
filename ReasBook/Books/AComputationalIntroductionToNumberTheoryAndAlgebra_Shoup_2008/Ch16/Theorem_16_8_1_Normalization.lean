/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Polynomial remainder over a field (Shoup, Theorem 16.17)

Source (Shoup, §16.4, p. 435, Theorem 16.17): for `g, f ∈ F[X]` with `f ≠ 0` the unique
`z` with `z ≡ g (mod f)` and `deg z < deg f` is `z := g mod f`. The concrete polynomial datum is
mathlib's Euclidean remainder `g % f` (defined as `g %ₘ (f * C f.leadingCoeff⁻¹)`); this module
owns the nontrivial-potential-free bridges between that remainder and the monic normalization
`f * C f.leadingCoeff⁻¹`. It does not introduce a competing copy of `Polynomial.mod`; a local
spelling of the remainder is only the `abbrev` `Ch16.polyRemainder`.
-/

@[expose] public section

open Polynomial

namespace Ch16

variable {F : Type u} [Field F]

/-- The monic normalization `f * C f.leadingCoeff⁻¹` of a polynomial `f`; it is monic and of the
same degree as `f` whenever `f ≠ 0`. -/
noncomputable def monicNormalizer (f : F[X]) : F[X] :=
  f * C (f.leadingCoeff)⁻¹

/-- The remainder of `g` modulo `f ∈ F[X]`, spelled out as mathlib's `Polynomial.mod`; it is the
source's `g mod f` of Theorem 16.8.1. -/
noncomputable abbrev polyRemainder (g f : F[X]) : F[X] := g % f

/-- A nonzero polynomial becomes monic after multiplying by the inverse of its leading
coefficient. -/
theorem monicNormalizer_monic {f : F[X]} (hf : f ≠ 0) : (monicNormalizer f).Monic :=
  monic_mul_leadingCoeff_inv hf

/-- The monic normalization preserves the degree of a nonzero polynomial. -/
theorem degree_monicNormalizer {f : F[X]} (hf : f ≠ 0) :
    (monicNormalizer f).degree = f.degree :=
  degree_mul_leadingCoeff_self_inv f

/-- The Euclidean remainder is the remainder modulo the monic normalization (for a nonzero
modulus; both sides are mathlib's `Polynomial.mod` by definition). -/
theorem polyRemainder_eq_mod_monicNormalizer (g f : F[X]) (hf : f ≠ 0) :
    polyRemainder g f = g %ₘ monicNormalizer f :=
  rfl

/-- The remainder is congruent to `g` modulo `f`. -/
theorem polyRemainder_modEq {g f : F[X]} (hf : f ≠ 0) :
    PolynomialModEq f (polyRemainder g f) g :=
  sorry

/-- The remainder has degree smaller than that of a nonzero modulus. -/
theorem polyRemainder_degree_lt {g f : F[X]} (hf : f ≠ 0) :
    degree (polyRemainder g f) < degree f :=
  sorry

/-- The remainder exhibits the "namely, `z := g mod f`" clause of Theorem 16.8.1: a polynomial
`z` is congruent to `g` modulo `f` with degree below `deg f` exactly when `z = g % f`. -/
theorem PolynomialModEq.eq_polyRemainder_of_degree_lt {g f z : F[X]} (hf : f ≠ 0) :
    (PolynomialModEq f z g ∧ degree z < degree f) ↔ z = polyRemainder g f :=
  sorry

end Ch16

end
