/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Exercise 7.5.15: prime and maximal ideals in `ℤ`, domains, `ℤ[X]`, and `F[X, Y]`

Shoup, §7.3 Ideals and quotient rings (Exercise 7.39 within the source, carried under this item's
label `Exercise 7.5.15`), treats four families of examples of prime and maximal ideals:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 208.








The mathematical vocabulary is mathlib's: prime and maximal ideals are `Ideal.IsPrime` and
`Ideal.IsMaximal`, the generated ideals are `Ideal.span {·}` (`Ideal.span {X, p}` for `(X, p)`),
`ℤ` is the ring `ℤ`, and the polynomial rings are `Polynomial ℤ` and `MvPolynomial (Fin 2) F` with
`MvPolynomial.X 0` read as `X` and `MvPolynomial.X 1` as `Y`. These specialized ring-wise and
domain-wise facts are not themselves mathlib owners: they are thin source-facing statements
over the canonical API. Clause (a)'s classification is a thin bridge over `Ideal.isPrime_int_iff`,
combined with `IsPrime.to_maximal_ideal` for the principal prime ideals of `ℤ` and
`Ideal.IsMaximal.isPrime` for the converse; clause (b) uses
`Ideal.Quotient.maximal_ideal_iff_isField_quotient` together with the canonical field-equivalence
bridge between `D` and `D ⧸ ⊥`. Each independent source clause is an atomic labeled declaration
with contiguous suffixes `(1)`–`(15)`; all bodies are `:= sorry`: this is the statement stage.
-/

public section

universe u

namespace Ch7

/-! ### Clause (a): the ring `ℤ` -/

/-- **Exercise 7.5.15 (1)**. Source clause (a): in `ℤ`, the ideal `{0}` is prime. -/
theorem exercise_7_5_15_int_bot_isPrime : (⊥ : Ideal ℤ).IsPrime :=
  sorry

/-- **Exercise 7.5.15 (2)**. Source clause (a): in `ℤ`, the ideal `{0}` is not maximal. -/
theorem exercise_7_5_15_int_bot_not_isMaximal : ¬ (⊥ : Ideal ℤ).IsMaximal :=
  sorry

/-- **Exercise 7.5.15 (3)**. Source clause (a): in `ℤ`, the maximal ideals are precisely the ideals
`pℤ` for prime `p`. This is a thin bridge over mathlib's `Ideal.isPrime_int_iff`, which excludes
`⊥` and classifies the nonzero prime ideals of `ℤ` as `span {p}` for `Nat.Prime p`;
for the forward direction the principal ideal is prime, hence maximal by
`IsPrime.to_maximal_ideal`, while the converse is `Ideal.IsMaximal.isPrime` for the prime element
`p : ℤ` (`Ideal.span_singleton_prime`). The witness ranges over integers, so `Prime p` also
captures negative generators such as `-2` with `(-2)ℤ = 2ℤ`. -/
theorem exercise_7_5_15_int_isMaximal_iff (I : Ideal ℤ) :
    I.IsMaximal ↔ ∃ p : ℤ, Prime p ∧ I = Ideal.span {p} :=
  sorry

/-! ### Clause (b): the zero ideal of an integral domain -/

/-- **Exercise 7.5.15 (4)**. Source clause (b): in an integral domain `D`, the ideal `{0}` is
prime. -/
theorem exercise_7_5_15_domain_bot_isPrime (D : Type u) [CommRing D] [IsDomain D] :
    (⊥ : Ideal D).IsPrime :=
  sorry

/-- **Exercise 7.5.15 (5)**. Source clause (b): in an integral domain `D`, the ideal `{0}` is
maximal if and only if `D` is a field. This is the textbook wording of
`Ideal.Quotient.maximal_ideal_iff_isField_quotient` for `I = ⊥`, combined with the canonical
ring-equivalence bridge `D ≃+* D ⧸ ⊥` (which carries `IsField` across the equivalence). -/
theorem exercise_7_5_15_domain_bot_isMaximal_iff (D : Type u) [CommRing D] [IsDomain D] :
    (⊥ : Ideal D).IsMaximal ↔ IsField D :=
  sorry

/-! ### Clause (c): the ring `ℤ[X]` -/

/-- **Exercise 7.5.15 (6)**. Source clause (c): for a prime `p`, the ideal `(X, p)` of `ℤ[X]` is
maximal. Its quotient is `ZMod p`. -/
theorem exercise_7_5_15_intPoly_span_X_p_isMaximal (p : ℕ) (hp : Nat.Prime p) :
    (Ideal.span {Polynomial.X, (p : Polynomial ℤ)}).IsMaximal :=
  sorry

/-- **Exercise 7.5.15 (7)**. Source clause (c): the principal ideal `(X)` of `ℤ[X]` is prime. -/
theorem exercise_7_5_15_intPoly_span_X_isPrime :
    (Ideal.span ({Polynomial.X} : Set (Polynomial ℤ))).IsPrime :=
  sorry

/-- **Exercise 7.5.15 (8)**. Source clause (c): the principal ideal `(X)` of `ℤ[X]` is not
maximal; its quotient is `ℤ`, which is not a field. -/
theorem exercise_7_5_15_intPoly_span_X_not_isMaximal :
    ¬ (Ideal.span ({Polynomial.X} : Set (Polynomial ℤ))).IsMaximal :=
  sorry

/-- **Exercise 7.5.15 (9)**. Source clause (c): for a prime `p`, the principal ideal `(p)` of
`ℤ[X]` is prime. Its quotient is `(ZMod p)[X]`, an integral domain. -/
theorem exercise_7_5_15_intPoly_span_p_isPrime (p : ℕ) (hp : Nat.Prime p) :
    (Ideal.span ({(p : Polynomial ℤ)} : Set (Polynomial ℤ))).IsPrime :=
  sorry

/-- **Exercise 7.5.15 (10)**. Source clause (c): for a prime `p`, the principal ideal `(p)` of
`ℤ[X]` is not maximal. Its quotient `(ZMod p)[X]` is not a field. -/
theorem exercise_7_5_15_intPoly_span_p_not_isMaximal (p : ℕ) (hp : Nat.Prime p) :
    ¬ (Ideal.span ({(p : Polynomial ℤ)} : Set (Polynomial ℤ))).IsMaximal :=
  sorry

/-! ### Clause (d): the ring `F[X, Y]` -/

/-- **Exercise 7.5.15 (11)**. Source clause (d): over a field `F`, the ideal `(X, Y)` of `F[X, Y]`
is maximal. Its quotient is `F`. -/
theorem exercise_7_5_15_mvPoly_span_X_Y_isMaximal (F : Type u) [Field F] :
    (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 2) F))).IsMaximal :=
  sorry

/-- **Exercise 7.5.15 (12)**. Source clause (d): over a field `F`, the principal ideal `(X)` of
`F[X, Y]` is prime. The quotient `F[X, Y]/(X)` is `F[Y]`, an integral domain. -/
theorem exercise_7_5_15_mvPoly_span_X_isPrime (F : Type u) [Field F] :
    (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) F))).IsPrime :=
  sorry

/-- **Exercise 7.5.15 (13)**. Source clause (d): over a field `F`, the principal ideal `(X)` of
`F[X, Y]` is not maximal. The quotient `F[X, Y]/(X)` is `F[Y]`, which is not a field, so `(X)` is
a proper non-maximal prime. -/
theorem exercise_7_5_15_mvPoly_span_X_not_isMaximal (F : Type u) [Field F] :
    ¬ (Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) F))).IsMaximal :=
  sorry

/-- **Exercise 7.5.15 (14)**. Source clause (d): over a field `F`, the principal ideal `(Y)` of
`F[X, Y]` is prime. The quotient `F[X, Y]/(Y)` is `F[X]`, an integral domain. -/
theorem exercise_7_5_15_mvPoly_span_Y_isPrime (F : Type u) [Field F] :
    (Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) F))).IsPrime :=
  sorry

/-- **Exercise 7.5.15 (15)**. Source clause (d): over a field `F`, the principal ideal `(Y)` of
`F[X, Y]` is not maximal. The quotient `F[X, Y]/(Y)` is `F[X]`, which is not a field, so `(Y)` is
a proper non-maximal prime. -/
theorem exercise_7_5_15_mvPoly_span_Y_not_isMaximal (F : Type u) [Field F] :
    ¬ (Ideal.span ({MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) F))).IsMaximal :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Exercise 7.5.15.
#check @Ideal.IsPrime
#check @Ideal.IsMaximal
#check @Ideal.isPrime_int_iff
#check @Ideal.Quotient.maximal_ideal_iff_isField_quotient
#check @Polynomial.X
#check @MvPolynomial.X
