/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Polynomial.Quotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
import Mathlib.FieldTheory.Finite.Basic
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence

/-!
# The Frobenius congruence at a prime modulus (Shoup Theorem 21.1)

Shoup's Theorem 21.1: for a prime `n` and any `a ∈ Z_n`, the identity `(X + a)^n = X^n + a` holds in
`Z_n[X]`. This is the prime-modulus step-5 congruence used by the correctness proof of Algorithm AKS
(source Theorem 21.4). It is stated here in the generic form "in a commutative ring of
characteristic `p`, `(X + a)^p = X^p + a^p`", the content of the binomial expansion
`Commute.add_pow_prime_eq` once the middle term `p * ...` vanishes in characteristic `p`.
-/

public section

namespace AKS

variable {R : Type u} [CommRing R]

/-- Shoup's Theorem 21.1, polynomial form: for a prime `p`, in a commutative ring `R` of
characteristic `p`, and any element `a : R`, the polynomials `(X + a)^p` and `X^p + a^p` are equal in
`R[X]`. -/
theorem polynomial_add_pow_prime_eq (p : ℕ) (hp : p.Prime) [CharP R p] (a : R) :
    (Polynomial.X + Polynomial.C a) ^ p = Polynomial.X ^ p + Polynomial.C (a ^ p) := by
  simpa [CharP.cast_eq_zero (Polynomial R) p, map_pow] using
    add_pow_prime_eq hp (Polynomial.X : Polynomial R) (Polynomial.C a)

/-- Shoup's Theorem 21.1, congruence form modulo `X^r − 1`: for a prime `p`, in a commutative
ring `R` of characteristic `p` with `1 < r`, the classes of `(X + a)^p` and `X^p + a^p` in
`R[X] ⧸ (X^r − 1)` coincide. -/
theorem prime_congruence_holds (p r : ℕ) (hp : p.Prime) [CharP R p] (hr : 1 < r) (a : R) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial R)))
        ((Polynomial.X + Polynomial.C a) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial R)))
        (Polynomial.X ^ p + Polynomial.C (a ^ p)) :=
  congrArg _ (polynomial_add_pow_prime_eq p hp a)

/-- Specification form of `AKS.prime_congruence_holds`: in a commutative ring of characteristic a
prime `p`, the step-5 congruence `(X + a)^p ≡ X^p + a^p (mod X^r − 1)` holds for the constant
coefficient `a` if and only if the two polynomials are already equal in `R[X]`. -/
theorem prime_congruence_holds_iff (p r : ℕ) (hp : p.Prime) [CharP R p] (hr : 1 < r) (a : R) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial R)))
        ((Polynomial.X + Polynomial.C a) ^ p)
      = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial R)))
        (Polynomial.X ^ p + Polynomial.C (a ^ p))
    ↔ (Polynomial.X + Polynomial.C a) ^ p = Polynomial.X ^ p + Polynomial.C (a ^ p) :=
  ⟨fun _ ↦ polynomial_add_pow_prime_eq p hp a, fun h ↦ congrArg _ h⟩

/-- Source Theorem 21.1 specialized to `Z_n` at prime `n`: the identity `(X + j)^n = X^n + j` holds
as an identity of polynomials in `Z_n[X]`. -/
theorem zmod_polynomial_add_pow_prime_eq (n : ℕ) (hn : n.Prime) (j : ℕ) :
    (Polynomial.X + Polynomial.C ((j : ℕ) : ZMod n)) ^ n =
      Polynomial.X ^ n + Polynomial.C ((j : ℕ) : ZMod n) := by
  letI : Fact n.Prime := ⟨hn⟩
  simpa only [ZMod.pow_card] using
    polynomial_add_pow_prime_eq n hn (j : ZMod n)

/-- The `AKS.aksCongruence` form of Shoup's Theorem 21.1 at prime input: for prime `n` and any `r > 1`,
`(X + j)^n ≡ X^n + j (mod X^r − 1)` in `Z_n[X]`, independently of the procedure reaching step 5. -/
theorem aksCongruence_of_prime {n r j : ℕ} (hn : n.Prime) (hr : 1 < r) :
    aksCongruence n r j :=
  congrArg _ (zmod_polynomial_add_pow_prime_eq n hn j)

end AKS
