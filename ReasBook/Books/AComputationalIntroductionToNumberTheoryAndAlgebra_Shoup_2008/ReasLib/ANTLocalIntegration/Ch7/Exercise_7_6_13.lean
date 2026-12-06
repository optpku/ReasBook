/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_6_13_PolynomialCRT
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Int.Basic

/-!
# Exercise 7.6.13: the Chinese remainder theorem for `(ZMod (p * q))[X]`

Source Exercise 7.58: for distinct primes `p` and `q`, the polynomial ring `Z_n[X]` with
`n = p * q` is isomorphic to the product ring `Z_p[X] × Z_q[X]`.

Source dictionary: `Z_n` is `ZMod (p * q)`, the source's ring isomorphism is a bundled
`RingEquiv`, and `n = p * q` is represented by the literal index `p * q`.
-/

@[expose] public section

open Polynomial

namespace Ch7

/-- The coefficientwise regrouping `(ZMod p × ZMod q)[X] →+* (ZMod p)[X] × (ZMod q)[X]` of a
product of coefficient rings. -/
noncomputable def zmodPolynomialProdMap (p q : ℕ) :
    (ZMod p × ZMod q)[X] →+* (ZMod p)[X] × (ZMod q)[X] :=
  RingHom.prod (Polynomial.mapRingHom (RingHom.fst (ZMod p) (ZMod q)))
    (Polynomial.mapRingHom (RingHom.snd (ZMod p) (ZMod q)))

/-- The coefficientwise regrouping `(ZMod p × ZMod q)[X] ≃+* (ZMod p)[X] × (ZMod q)[X]` of a
product of coefficient rings. -/
noncomputable def zmodPolynomialProdEquiv (p q : ℕ) :
    (ZMod p × ZMod q)[X] ≃+* (ZMod p)[X] × (ZMod q)[X] where
  toFun := zmodPolynomialProdMap p q
  invFun := Polynomial.prodPiInverse (ZMod p) (ZMod q)
  left_inv := Polynomial.prodPi_leftInverse (ZMod p) (ZMod q)
  right_inv := Polynomial.prodPi_rightInverse (ZMod p) (ZMod q)
  map_mul' := map_mul _
  map_add' := map_add _

/-- The coprime hypothesis used by the source: for distinct primes `p` and `q`, the ideals `(p)`
and `(q)` of `ℤ` are coprime. -/
theorem isCoprime_span_intPrimes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    IsCoprime (Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ))
      (Ideal.span ({((q : ℕ) : ℤ)} : Set ℤ)) := by
  rw [Ideal.isCoprime_span_singleton_iff, Int.isCoprime_iff_nat_coprime,
    Int.natAbs_natCast, Int.natAbs_natCast]
  rw [hp.coprime_iff_not_dvd]
  intro hpdiv
  rcases hq.eq_one_or_self_of_dvd p hpdiv with hp1 | hpq
  · exact hp.ne_one hp1
  · exact hne hpq

/-- For natural numbers `p` and `q`, the ideal `(p) * (q)` is the principal ideal `(p * q)`. -/
theorem span_intPrimeProduct_eq_span_mul (p q : ℕ) :
    Ideal.span ({((p * q : ℕ) : ℤ)} : Set ℤ) =
      Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ) * Ideal.span ({((q : ℕ) : ℤ)} : Set ℤ) :=
  (Ideal.span_singleton_mul_span_singleton ((p : ℕ) : ℤ) ((q : ℕ) : ℤ)).symm.trans (by simp)

/-- Reindexing `(p * q)` to the product ideal `(p) * (q)`, applied to every coefficient. -/
noncomputable def intPolynomialCrtReindex (p q : ℕ) :
    (ℤ ⧸ Ideal.span ({((p * q : ℕ) : ℤ)} : Set ℤ))[X] ≃+*
      (ℤ ⧸ (Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ) *
        Ideal.span ({((q : ℕ) : ℤ)} : Set ℤ)))[X] :=
  Polynomial.mapRingEquiv (Ideal.quotEquivOfEq (span_intPrimeProduct_eq_span_mul p q))

/-- The `ZMod (p * q)` coefficient ring identified with the integer quotient by `(p * q)`, applied
to every coefficient. -/
noncomputable def zmodPolynomialCrtReindex (n : ℕ) :
    (ZMod n)[X] ≃+* (ℤ ⧸ Ideal.span ({((n : ℕ) : ℤ)} : Set ℤ))[X] :=
  Polynomial.mapRingEquiv (Int.quotientSpanNatEquivZMod n).symm

/-- The ring `ZMod (p * q)` is canonically the product of the rings `ZMod p` and `ZMod q` for
distinct primes `p` and `q`; this is the coefficient Chinese remainder theorem of the source. -/
noncomputable def intPolynomialToZModProdEquiv (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    (ℤ ⧸ Ideal.span ({((p * q : ℕ) : ℤ)} : Set ℤ))[X] ≃+* (ZMod p × ZMod q)[X] :=
    (intPolynomialCrtReindex p q).trans
    ((Polynomial.coeffCrtEquiv
      (Ideal.span ({((p : ℕ) : ℤ)} : Set ℤ))
      (Ideal.span ({((q : ℕ) : ℤ)} : Set ℤ))
      (isCoprime_span_intPrimes p q hp hq hne)).trans
    (Polynomial.mapRingEquiv
      (RingEquiv.prodCongr (Int.quotientSpanNatEquivZMod p)
        (Int.quotientSpanNatEquivZMod q))))

/-- **Exercise 7.6.13** (source Exercise 7.58): for distinct primes `p` and `q`, the polynomial
ring `(ZMod (p * q))[X]` is isomorphic to the product ring `(ZMod p)[X] × (ZMod q)[X]`. -/
noncomputable def exercise_7_6_13 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (ZMod (p * q))[X] ≃+* (ZMod p)[X] × (ZMod q)[X] :=
  (zmodPolynomialCrtReindex (p * q)).trans
    ((intPolynomialToZModProdEquiv p q hp hq hne).trans (zmodPolynomialProdEquiv p q))

/-- `Ch7.exercise_7_6_13` reduces every coefficient modulo `p` and modulo `q`: the first coordinate
is the class of `g` in `ZMod p[X]` and the second its class in `ZMod q[X]`. -/
theorem exercise_7_6_13_apply_mk (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (g : ℤ[X]) :
    exercise_7_6_13 p q hp hq hne (Polynomial.mapRingHom (Int.castRingHom (ZMod (p * q))) g) =
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) g,
        Polynomial.mapRingHom (Int.castRingHom (ZMod q)) g) :=
  sorry

end Ch7
