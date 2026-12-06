/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Exercise 16.17.25 (Shoup, Exercise 16.47): reduction criterion for irreducibility

Let `D` be a UFD, `p ∈ D` irreducible, and `f ∈ D[X]` primitive with `p ∤ lc f`. Reducing the
coefficients of `f` along the natural map `D ⟶ D ⧸ Ideal.span {p}` gives `f̄ ∈ (D/pD)[X]`.
The exercise says that `f̄` irreducible implies `f` irreducible.
-/

public section

open Polynomial

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]

/-- Exercise 16.17.25 (Exercise 16.47 in the source): let `D` be a UFD, `p ∈ D` irreducible
with `D ⧸ Ideal.span {p}` a domain, and `f ∈ D[X]` primitive such that `p ∤ lc f`. If the
coefficient-wise reduction `f̄ ∈ (D/pD)[X]` is irreducible, then `f` is irreducible in `D[X]`.

Here `p ∤ lc f` is stated as `f.leadingCoeff ∉ Ideal.span {p}` and
`f̄ = Polynomial.map (Ideal.Quotient.mk (Ideal.span {p})) f`. -/
theorem reduction_irreducible_of_isPrimitive_of_not_dvd_leadingCoeff
    {p : D} {f : Polynomial D} (hp : Irreducible p)
    (hdom : IsDomain (D ⧸ Ideal.span ({p} : Set D))) (hprim : f.IsPrimitive)
    (hlc : f.leadingCoeff ∉ Ideal.span ({p} : Set D))
    (hred : Irreducible (f.map (Ideal.Quotient.mk (Ideal.span ({p} : Set D))))) :
    Irreducible f :=
  sorry

/-- The reduction criterion needs no separate domain hypothesis:
in a UFD the span of the irreducible element is a prime ideal. -/
theorem irreducible_of_reduction_mod_irreducible
    {p : D} {f : Polynomial D} (hp : Irreducible p) (hprim : f.IsPrimitive)
    (hlc : ¬ p ∣ f.leadingCoeff)
    (hred : Irreducible (f.map (Ideal.Quotient.mk (Ideal.span ({p} : Set D))))) :
    Irreducible f := sorry

end

/- Exercise 16.17.25 canonical anchors: the quotient map, coefficient-wise reduction, the
principal-ideal form of `p ∣ c`, coefficient/leading-coefficient API, and the Gauss-lemma
transport used as a style model. -/
#check @Ideal.Quotient.mk
#check @Polynomial.map
#check @Ideal.mem_span_singleton
#check @Polynomial.coeff_map
#check @Polynomial.coeff_mul_degree_add_degree
#check @Polynomial.natTrailingDegree_mul
#check @Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective
