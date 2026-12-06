/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Exercise 7.5.14: prime/maximal ideals via their quotient rings

Shoup, §7.3 Ideals and quotient rings (Exercise 7.38, source line ~11285). The source recalls that
an ideal `I` of a ring `R` is *prime* if `I ⊊ R` and `ab ∈ I` implies `a ∈ I` or `b ∈ I`,
and is
*maximal* if `I ⊊ R` and there is no ideal `J` with `I ⊊ J ⊊ R`. It then asks to show:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 208.



These are exactly mathlib's `Ideal.Quotient.isDomain_iff_prime`,
`Ideal.Quotient.maximal_ideal_iff_isField_quotient`, and `Ideal.IsMaximal.isPrime` (with the
priority-`100` instance `Ideal.IsMaximal.isPrime'`). Following the
decision ladder, the reusable mathematical owners stay mathlib's `Ideal.IsPrime`, `Ideal.IsMaximal`,
`IsDomain`, `IsField` API, and the `R ⧸ I` quotient of `Definition_7_5_5`; the three labeled
source-facing entries below are thin bridges exposing the textbook wordings as atomic statements
(clause suffixes `(1)`, `(2)`, `(3)`). The defining side conditions `I ⊊ R` and
`ab ∈ I → a ∈ I ∨ b ∈ I` are carried internally by `Ideal.IsPrime`
(see `Ideal.isPrime_iff`),
so they are not re-exposed here.
Bridge bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-- **Exercise 7.5.14 (1)**. Source clause (a): an ideal `I` of a ring `R` is prime if and only if
the quotient ring `R ⧸ I` is an integral domain. This is the textbook wording of mathlib's
`Ideal.Quotient.isDomain_iff_prime` (note the opposite argument order). -/
theorem theorem_7_5_14_prime_iff_isDomain {R : Type u} [CommRing R] (I : Ideal R) :
    I.IsPrime ↔ IsDomain (R ⧸ I) :=
  sorry

/-- **Exercise 7.5.14 (2)**. Source clause (b): an ideal `I` of a ring `R` is maximal if and only if
the quotient ring `R ⧸ I` is a field. This is the textbook wording of mathlib's
`Ideal.Quotient.maximal_ideal_iff_isField_quotient`. -/
theorem theorem_7_5_14_maximal_iff_isField {R : Type u} [CommRing R] (I : Ideal R) :
    I.IsMaximal ↔ IsField (R ⧸ I) :=
  sorry

/-- **Exercise 7.5.14 (3)**. Source clause (c): every maximal ideal of a ring `R` is also prime.
This is mathlib's `Ideal.IsMaximal.isPrime`; the canonical ambient reading is the priority-`100`
instance `Ideal.IsMaximal.isPrime'`. -/
theorem theorem_7_5_14_isMaximal_isPrime {R : Type u} [CommRing R] {I : Ideal R}
    (h : I.IsMaximal) : I.IsPrime :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.5.14, plus the source-facing bridge declarations.
#check @Ideal.Quotient.isDomain_iff_prime
#check @Ideal.Quotient.maximal_ideal_iff_isField_quotient
#check @Ideal.IsMaximal.isPrime
#check @Ideal.IsPrime
#check @Ideal.IsMaximal
#check @IsDomain
#check @IsField
#check @Ch7.theorem_7_5_14_prime_iff_isDomain
#check @Ch7.theorem_7_5_14_maximal_iff_isField
#check @Ch7.theorem_7_5_14_isMaximal_isPrime
