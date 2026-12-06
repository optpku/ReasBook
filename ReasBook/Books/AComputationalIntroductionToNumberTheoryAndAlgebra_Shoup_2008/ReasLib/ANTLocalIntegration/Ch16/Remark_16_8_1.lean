/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Units

/-!
# Remark 16.8.1: polynomial congruences

Source (Shoup, §16.4, p. 435). Many of the results from Chapter 2 on congruences modulo a
positive integer `n` carry over almost verbatim to congruences modulo a non-zero polynomial
`f ∈ F[X]`. The proofs are essentially the same as in the integer case, and are omitted for the
most part. Throughout §16.4, `F` denotes a field.

Translation. The remark asserts no theorem by itself; it introduces the relation "congruence
modulo `f`" on which the following results (Shoup's Theorems 16.17 and 16.18, formalized as
`Ch16/Theorem_16_8_2.lean` and its companions) are phrased. Mathlib already owns congruence
modulo an ideal as `SModEq` with notation `a ≡ b [SMOD I]`, and congruence modulo `f` is the
instance for the principal ideal `Ideal.span {f}`; definitionally this is `f ∣ a - b`.
`Ch16.PolynomialModEq` names this relation so that downstream statements can write
`PolynomialModEq f a b` instead of repeating the `Ideal.span` plumbing. The source's standing
assumption `f ≠ 0` is recorded explicitly on the source-facing lemmas below, while the relation
itself is defined for every `f` (as `f = 0` simply gives equality).

The canonical owners reused here are `SModEq`, `Ideal.span`, the quotient
`R[X] ⧸ Ideal.span {f}` with `Ideal.Quotient.mk`, and the remainder `Polynomial.modByMonic`.
No claim is made about `F[X] ⧸ (f)` being a field or being isomorphic to `RatFunc F`.
-/

@[expose] public section

open Polynomial

variable {R : Type u} [CommRing R]

namespace Ch16

/-- Remark 16.8.1 (Shoup, §16.4, p. 435). Many of the results from Chapter 2 on congruences
modulo a positive integer `n` carry over almost verbatim to congruences modulo a non-zero
polynomial `f ∈ F[X]`; here `F` is the field fixed throughout §16.4 and `f ≠ 0` is the source's
standing hypothesis on the modulus. The relation introduced by the remark is congruence modulo
the principal ideal `Ideal.span {f}`: `a` and `b` are congruent modulo `f` exactly when they are
congruent modulo `Ideal.span {f}` in the canonical mathlib sense, that is, when
`f ∣ a - b`. The relation itself is stated for any commutative ring and any polynomial `f`
(for `f = 0` it reduces to equality), so that the Chapter 2 results can be phrased over it. -/
abbrev PolynomialModEq (f a b : R[X]) : Prop :=
  SModEq (Ideal.span ({f} : Set R[X])) a b

/-- Congruence modulo `f` means that `f` divides the difference `a - b`. -/
theorem PolynomialModEq.iff_dvd (f a b : R[X]) :
    PolynomialModEq f a b ↔ f ∣ a - b :=
  sorry

/-- The divisor form with the difference written as `b - a`. -/
theorem PolynomialModEq.iff_dvd_sub (f a b : R[X]) :
    PolynomialModEq f a b ↔ f ∣ b - a :=
  sorry

/-- Polynomial congruence is equality of images in the quotient ring `R[X] ⧸ (f)`. -/
theorem PolynomialModEq.iff_mk_eq (f a b : R[X]) :
    PolynomialModEq f a b ↔
      Ideal.Quotient.mk (Ideal.span ({f} : Set R[X])) a =
        Ideal.Quotient.mk (Ideal.span ({f} : Set R[X])) b :=
  sorry

/-- Polynomial congruence is reflexive. -/
theorem PolynomialModEq.refl (f a : R[X]) : PolynomialModEq f a a :=
  sorry

/-- Polynomial congruence is symmetric. -/
theorem PolynomialModEq.symm {f a b : R[X]} (hab : PolynomialModEq f a b) :
    PolynomialModEq f b a :=
  sorry

/-- Polynomial congruence is transitive. -/
theorem PolynomialModEq.trans {f a b c : R[X]} (hab : PolynomialModEq f a b)
    (hbc : PolynomialModEq f b c) : PolynomialModEq f a c :=
  sorry

/-- Polynomial congruence is compatible with addition. -/
theorem PolynomialModEq.add {f a₁ b₁ a₂ b₂ : R[X]}
    (h₁ : PolynomialModEq f a₁ b₁) (h₂ : PolynomialModEq f a₂ b₂) :
    PolynomialModEq f (a₁ + a₂) (b₁ + b₂) :=
  sorry

/-- Polynomial congruence is compatible with multiplication. -/
theorem PolynomialModEq.mul {f a₁ b₁ a₂ b₂ : R[X]}
    (h₁ : PolynomialModEq f a₁ b₁) (h₂ : PolynomialModEq f a₂ b₂) :
    PolynomialModEq f (a₁ * a₂) (b₁ * b₂) :=
  sorry

/-- If `f` divides `a - b`, then `a` and `b` are congruent modulo `f`. -/
theorem PolynomialModEq.of_dvd {f a b : R[X]} (h : f ∣ a - b) :
    PolynomialModEq f a b :=
  sorry

/-- Congruent polynomials have equal remainders modulo a monic modulus. This is the transport
underlying the canonical reduced representative of Shoup's Theorem 16.17. -/
theorem modByMonic_congr_of_monic {f : R[X]} (hf : f.Monic) {a b : R[X]}
    (hab : PolynomialModEq f a b) : a %ₘ f = b %ₘ f :=
  sorry

/-- A polynomial is congruent to its remainder modulo a monic modulus. -/
theorem PolynomialModEq.modByMonic {f a : R[X]} (hf : f.Monic) :
    PolynomialModEq f a (a %ₘ f) :=
  sorry

/-- The remainder of `a` modulo a monic modulus has degree smaller than the modulus degree, when
the modulus has positive degree. -/
theorem PolynomialModEq.modByMonic_natDegree_lt {R : Type u} [CommRing R] [Nontrivial R]
    {f a : R[X]} (hf : f.Monic) (hdeg : f.natDegree ≠ 0) :
    (a %ₘ f).natDegree < f.natDegree :=
  sorry

end Ch16

end

-- Canonical mathlib owners of the notions appearing in Remark 16.8.1, reused directly.
#check @SModEq
#check @SModEq.sub_mem
#check @SModEq.refl
#check @SModEq.idealQuotientMk
#check @Ideal.span
#check @Ideal.mem_span_singleton
#check @Ideal.Quotient.mk_eq_mk_iff_sub_mem
#check @Polynomial.modByMonic
#check @Polynomial.natDegree_modByMonic_lt
#check @Polynomial.modByMonic_eq_of_dvd_sub
