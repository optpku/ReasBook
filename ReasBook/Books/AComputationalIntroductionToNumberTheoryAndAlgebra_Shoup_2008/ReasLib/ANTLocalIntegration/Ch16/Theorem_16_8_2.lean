/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_3
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Theorem 16.8.2: the linear polynomial congruence `g·z ≡ h (mod f)`

Source (Shoup, Theorem 16.18). Let `g, f ∈ F[X]` with `f ≠ 0`, and let `d := gcd(g, f)`.

* (i) For every `h ∈ F[X]`, the congruence `g·z ≡ h (mod f)` has a solution `z ∈ F[X]` if and only
  if `d ∣ h`.
* (ii) For every `z ∈ F[X]`, we have `g·z ≡ 0 (mod f)` if and only if `z ≡ 0 (mod f/d)`.
* (iii) For all `z, z' ∈ F[X]`, we have `g·z ≡ g·z' (mod f)` if and only if `z ≡ z' (mod f/d)`.

This is the polynomial analogue of the integer Theorem 2.5; "congruence mod `f`" is congruence
modulo the principal ideal `(f) = Ideal.span {f}`. Throughout, `F` is a field.

Translation. The congruence is mathlib's `SModEq` over the ideal `Ideal.span {f}`, written with the
`[SMOD ...]` notation, so `g·z ≡ h (mod f)` is `g * z ≡ h [SMOD Ideal.span {f}]` (definitionally
`f ∣ g * z - h`). The designated `d := gcd(g, f)` is the monic-normalized `EuclideanDomain.gcd g f`
on `F[X]`, which is available once `F` has decidable equality; it is written out as a term rather
than introduced as a separate parameter, so no chosen representative enters the statement. The three
source clauses become the three atomic theorems below, with the source's following cancellation-law
sentence carried by the companion `Polynomial.mul_modEq_iff_gcd_eq_one`.
-/

@[expose] public section

open Polynomial

variable {F : Type u} [Field F]

namespace Ch16

/-- **Theorem 16.8.2 (i)** (Shoup, Theorem 16.18 (i)). For `g, f ∈ F[X]` with `f ≠ 0`, and every
`h ∈ F[X]`, the congruence `g·z ≡ h (mod f)` has a solution `z ∈ F[X]` if and only if
`gcd(g, f) ∣ h`. Here `d := gcd(g, f)` is the monic-normalized polynomial gcd and `mod f` is
`SModEq` over `Ideal.span {f}`. -/
theorem solvable_iff_gcd_dvd [DecidableEq F] (g f : F[X]) (hf : f ≠ 0) (h : F[X]) :
    (∃ z : F[X], g * z ≡ h [SMOD Ideal.span ({f} : Set F[X])]) ↔
      EuclideanDomain.gcd g f ∣ h :=
  sorry

/-- **Theorem 16.8.2 (ii)** (Shoup, Theorem 16.18 (ii)). For `g, f ∈ F[X]` with `f ≠ 0` and every
`z ∈ F[X]`, the congruence `g·z ≡ 0 (mod f)` holds if and only if `z ≡ 0 (mod f/d)`, where
`d := gcd(g, f)` is the monic-normalized polynomial gcd. -/
theorem mul_modEq_zero_iff [DecidableEq F] (g f : F[X]) (hf : f ≠ 0) (z : F[X]) :
    g * z ≡ 0 [SMOD Ideal.span ({f} : Set F[X])] ↔
      z ≡ 0 [SMOD Ideal.span ({f / EuclideanDomain.gcd g f} : Set F[X])] :=
  sorry

/-- **Theorem 16.8.2 (iii)** (Shoup, Theorem 16.18 (iii)). For `g, f ∈ F[X]` with `f ≠ 0` and all
`z, z' ∈ F[X]`, the congruence `g·z ≡ g·z' (mod f)` holds if and only if `z ≡ z' (mod f/d)`, where
`d := gcd(g, f)` is the monic-normalized polynomial gcd. -/
theorem mul_modEq_iff [DecidableEq F] (g f : F[X]) (hf : f ≠ 0) (z z' : F[X]) :
    g * z ≡ g * z' [SMOD Ideal.span ({f} : Set F[X])] ↔
      z ≡ z' [SMOD Ideal.span ({f / EuclideanDomain.gcd g f} : Set F[X])] :=
  sorry

/-- **Theorem 16.8.2** (cancellation law, source prose following Theorem 16.18). If
`gcd(g, f) = 1` and `g·z ≡ g·z' (mod f)` with `f ≠ 0`, then `z ≡ z' (mod f)`. This is the
`d = 1` specialization of `mul_modEq_iff`, recovering the source's cancellation sentence
for polynomial congruences. -/
theorem mul_modEq_iff_gcd_eq_one [DecidableEq F] (g f : F[X]) (hf : f ≠ 0)
    (hg : EuclideanDomain.gcd g f = 1) (z z' : F[X])
    (h : g * z ≡ g * z' [SMOD Ideal.span ({f} : Set F[X])]) :
    z ≡ z' [SMOD Ideal.span ({f} : Set F[X])] :=
  sorry

end Ch16

end

-- Canonical mathlib owners of the objects appearing in Theorem 16.8.2, reused directly.
#check @SModEq
#check @Ideal.span
#check @SModEq.mul
#check @SModEq.idealQuotientMk
#check @EuclideanDomain.gcd
#check @dvd_gcd_iff
#check @Ideal.Quotient.eq_zero_iff_dvd
