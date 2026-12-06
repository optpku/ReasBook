/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.IrreducibleCount
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Products of monic irreducible polynomials of a fixed degree

For a finite field `F` and a natural number `k`, the polynomial `P k` is the product of all
monic irreducible polynomials in `F[X]` of degree exactly `k`. The index type is the finite
subtype of `Polynomial.MonicDegreeEq F k` consisting of irreducible polynomials, so that the
product is an ordinary `Finset` product of the underlying polynomials. This module records the
product owner together with its spec, monic, degree and zero-degree API.
-/

@[expose] public section

universe u

open Polynomial

namespace Ch19

/-- `P k`: the product in `F[X]` of all monic irreducible polynomials over the finite field `F`
of degree exactly `k`. At `k = 0` the index type is empty, so `P 0 = 1`. -/
noncomputable def monicIrreducibleProduct (F : Type u) [Field F] [Fintype F] (k : ℕ) : F[X] :=
  ∏ g : {g : MonicDegreeEq F k // Irreducible g.1}, g.1.1

/-- The product `P k` is the `Finset` product, over the subtype of monic irreducible
polynomials of degree `k`, of the underlying polynomials. -/
theorem mem_monicIrreducibleProduct (F : Type u) [Field F] [Fintype F] (k : ℕ) :
    monicIrreducibleProduct F k =
      ∏ g : {g : MonicDegreeEq F k // Irreducible g.1}, g.1.1 :=
  sorry

/-- The product `P k` of monic polynomials is monic. -/
theorem monic_monicIrreducibleProduct (F : Type u) [Field F] [Fintype F] (k : ℕ) :
    (monicIrreducibleProduct F k).Monic :=
  sorry

/-- The product `P k` has degree `k` times the number of monic irreducible polynomials of
degree `k` over `F`. -/
theorem natDegree_monicIrreducibleProduct (F : Type u) [Field F] [Fintype F] (k : ℕ) :
    (monicIrreducibleProduct F k).natDegree = k * Polynomial.numberOfMonicIrreducibles F k :=
  sorry

/-- `monicIrreducibleProduct F 0 = 1`: every monic polynomial of degree `0` is the constant `1`,
and `Irreducible (1 : F[X])` is false, so the product over
`{g : MonicDegreeEq F 0 // Irreducible g.1}` is empty and hence `1`. -/
theorem monicIrreducibleProduct_zero (F : Type u) [Field F] [Fintype F] :
    monicIrreducibleProduct F 0 = 1 :=
  sorry

end Ch19

end
