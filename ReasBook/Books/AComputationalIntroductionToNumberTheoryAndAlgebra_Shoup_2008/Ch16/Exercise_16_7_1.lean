/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Polynomial.ReverseIrreducible

/-!
# Irreducibility of the reverse polynomial

For an irreducible polynomial over a field, reading its coefficients in reverse order
produces another irreducible polynomial.
-/

@[expose] public section

open Polynomial

/-
Exercise 16.7.1. Over a field, an irreducible polynomial has irreducible coefficient
reversal.
-/
#check (Polynomial.irreducible_reverse_of_domain :
  ∀ {F : Type*} [Field F] {p : Polynomial F}, Irreducible p → p.coeff 0 ≠ 0 → Irreducible p.reverse)
