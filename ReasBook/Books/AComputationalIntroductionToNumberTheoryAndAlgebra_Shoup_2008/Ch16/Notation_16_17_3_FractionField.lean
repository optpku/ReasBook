/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Notation_16_17_3_MonicNormalForm
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Monic normal forms over a fraction field

For `D` a unique factorization domain and `K` a fraction field of `D`, the monic normal form of a
polynomial `p : D[X]` viewed in `K[X]` is `C (algebraMap D K p.leadingCoeff)⁻¹ * p.map
(algebraMap D K)`. This module records the transport of that formula and of products of factors.
-/

open Polynomial

/-- The monic normal form of the fraction-field image of `p : D[X]` is the source's
`C (algebraMap D K p.leadingCoeff)⁻¹ * p.map (algebraMap D K)`. -/
public theorem Polynomial.monicNormalForm_map_eq {D : Type u} {K : Type v} [CommRing D] [Field K]
    [Algebra D K] (hinj : Function.Injective (algebraMap D K)) (p : D[X]) :
    monicNormalForm (p.map (algebraMap D K)) =
      C ((algebraMap D K p.leadingCoeff)⁻¹) * p.map (algebraMap D K) :=
  sorry

/-- The monic normal form of a nonzero fraction-field image of `p : D[X]` is monic. -/
public theorem Polynomial.monicNormalForm_map_monic {D : Type u} {K : Type v} [CommRing D]
    [Field K] [Algebra D K] (hinj : Function.Injective (algebraMap D K))
    (p : D[X]) (hp : p ≠ 0) :
    Monic (monicNormalForm (p.map (algebraMap D K))) :=
  sorry

/-- The monic normal form of a product is the scalar multiple of the product. -/
public theorem Polynomial.monicNormalForm_prod {K : Type u} [Field K] {s : ℕ}
    (q : Fin s → K[X]) :
    monicNormalForm (∏ j, q j) = C (∏ j, q j).leadingCoeff⁻¹ * ∏ j, q j :=
  monicNormalForm_apply (∏ j, q j)

/-- Irreducible non-constant polynomials over a unique factorization domain are primitive. -/
public theorem Polynomial.isPrimitive_of_irreducible_of_natDegree_ne_zero {D : Type u}
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] {q : D[X]} (hq : Irreducible q)
    (hdeg : q.natDegree ≠ 0) : q.IsPrimitive :=
  sorry

/-- Gauss's lemma for monic normal forms: the monic associate in the fraction field of a
non-constant irreducible polynomial over `D` is irreducible. -/
public theorem Polynomial.irreducible_monicNormalForm_map {D : Type u} {K : Type v}
    [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] [Field K] [Algebra D K]
    [IsFractionRing D K] {q : D[X]} (hq : Irreducible q) (hdeg : q.natDegree ≠ 0) :
    Irreducible (monicNormalForm (q.map (algebraMap D K))) :=
  sorry

/-- Monic normal forms in a field of nonzero non-associate polynomials remain non-associate. -/
public theorem Polynomial.not_associated_monicNormalForm {K : Type u} [Field K] (p q : K[X])
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : ¬ Associated p q) :
    ¬ Associated (monicNormalForm p) (monicNormalForm q) :=
  sorry
