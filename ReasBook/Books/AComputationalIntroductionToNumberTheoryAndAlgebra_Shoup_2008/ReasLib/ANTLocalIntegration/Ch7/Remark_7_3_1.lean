/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_3_2_ConstantPolynomials
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Remark 7.3.1: constant polynomials and trivial polynomial rings

For a commutative ring `R`, the constant polynomials form a subring of `R[X]`, the embedded
`0_R` and `1_R` are the identities of `R[X]`, `R[X]` is trivial exactly when `R` is, and
coefficient extension along an injective ring homomorphism carries constant subrings
accordingly; the inclusion `R[X] ≤ E[X]` is recovered from the coefficient-extension
homomorphism `Polynomial.mapRingHom`.

The reusable owner `Polynomial.constantSubring`, its membership and coefficient API, and its
compatibility with `Polynomial.mapRingHom` live in
`Ch7.Definition_7_3_2_ConstantPolynomials`, the foundation module of Definition 7.3.2.
-/

public section

universe u v

open Polynomial

namespace Polynomial

variable {E : Type v} [CommRing E]

/-- Remark 7.3.1 (1): the set of constant polynomials forms a subring of `R[X]`, namely the
range `Polynomial.constantSubring R` of the coefficient embedding `Polynomial.C`. -/
theorem mem_constantSubring_iff_of_C_eq {R : Type u} [CommRing R] {p : R[X]} :
    p ∈ constantSubring R ↔ ∃ r : R, Polynomial.C r = p :=
  sorry

/-- Remark 7.3.1 (2): the embedded `0_R` is the additive identity of `R[X]`. -/
theorem C_zero_mem_constantSubring_of_eq {R : Type u} [CommRing R] :
    (Polynomial.C 0 : R[X]) = 0 :=
  sorry

/-- Remark 7.3.1 (3): the embedded `1_R` is the multiplicative identity of `R[X]`. -/
theorem C_one_mem_constantSubring_of_eq {R : Type u} [CommRing R] :
    (Polynomial.C 1 : R[X]) = 1 :=
  sorry

/-- Remark 7.3.1 (4): if `R` is the trivial ring, then so is `R[X]`, and conversely. -/
theorem subsingleton_iff_subsingleton_of_constant {R : Type u} [CommRing R] :
    Subsingleton R[X] ↔ Subsingleton R :=
  sorry

/-- Remark 7.3.1 (5): if `f : R →+* E` is an injective ring homomorphism, so `R` is realized as
a subring of `E` through `Subring R`, then the coefficient extension along `f.domRestrict S`
carries the constant polynomials over `S` into the constant polynomials over `E`;
thus `R[X]` sits inside `E[X]`. -/
theorem constantSubring_map_le {R : Type u} [CommRing R] {f : R →+* E}
    (h_inj : Function.Injective f) (S : Subring R) :
    (constantSubring S).map (Polynomial.mapRingHom (f.domRestrict S)) ≤ constantSubring E :=
  sorry

/-- Remark 7.3.1 (5), membership form: an injective coefficient extension carries, pointwise,
every constant polynomial of `S[X]` into the constant polynomials of `E[X]`. -/
theorem constantSubring_map_mem {R : Type u} [CommRing R] {f : R →+* E}
    (h_inj : Function.Injective f) (S : Subring R) (p : S[X])
    (hp : p ∈ constantSubring S) :
    Polynomial.map (f.domRestrict S) p ∈ constantSubring E :=
  sorry

theorem polynomial_subring_map_injective {R : Type u} [CommRing R]
    {f : R →+* E} (hf : Function.Injective f) :
    Function.Injective (Polynomial.mapRingHom f) := by
  sorry

end Polynomial

end
