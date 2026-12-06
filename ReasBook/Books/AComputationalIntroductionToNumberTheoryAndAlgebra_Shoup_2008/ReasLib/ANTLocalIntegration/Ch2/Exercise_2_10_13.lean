/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Data.Nat.Squarefree

/-!
# Exercise 2.10.13 (Shoup, Exercise 2.45): sums of two squares via the square-free part

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 63.



Translation dictionary: the square-free decomposition `n = a * b ^ 2` is carried by the explicit
parameters `a`, `b` with hypotheses `0 < b`, `Squarefree a` and `n = a * b ^ 2`, matching the
existence-and-uniqueness statement `Nat.existsUnique_sq_mul_squarefree_of_pos` of
`Ch1/Exercise_1_2_8`.
"`n` is the sum of two squares of integers" is stated in the canonical mathlib `ℕ` form
`∃ x y : ℕ, n = x ^ 2 + y ^ 2` used by the owner `Nat.eq_sq_add_sq_iff` (for positive `n`
this is equivalent to integer witnesses). "no prime `p ≡ 3 (mod 4)` divides `a`" is the
residue form
`∀ p, Nat.Prime p → p % 4 = 3 → ¬ p ∣ a`, with the source-literal congruence reading
`(p : ℤ) ≡ 3 [ZMOD 4]` kept in the `_modEq` companion.

The canonical owner of the underlying prime-exponent characterization is mathlib's
`Nat.eq_sq_add_sq_iff`, `(∃ x y, n = x ^ 2 + y ^ 2) ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 →
Even (padicValNat q n)`; the labeled declarations below are thin source-facing bridges over it,
using the hint's engines `Nat.sq_add_sq_mul` (Exercise 2.43) and `Nat.Prime.sq_add_sq` (Fermat).
-/

public section

namespace Nat

/-- Exercise 2.10.13 (1) (Shoup, Exercise 2.45): for a positive integer `n` written as
`n = a * b ^ 2` with `0 < b` and `a` square-free, `n` is the sum of two squares if and only if no
prime `p ≡ 3 (mod 4)` divides `a`. -/
theorem eq_sq_add_sq_iff_not_dvd_primeFactors_squarefreePart (n a b : ℕ) (hn : 0 < n) (hb : 0 < b)
    (ha : Squarefree a) (hnab : n = a * b ^ 2) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔ ∀ p, Nat.Prime p → p % 4 = 3 → ¬ p ∣ a :=
  sorry

/-- Exercise 2.10.13 (2), congruence reading: the same characterization as
`Nat.eq_sq_add_sq_iff_not_dvd_primeFactors_squarefreePart`, phrased with the source-literal
congruence `p ≡ 3 [ZMOD 4]` in place of the residue form `p % 4 = 3`. -/
theorem eq_sq_add_sq_iff_not_dvd_primeFactors_squarefreePart_modEq (n a b : ℕ) (hn : 0 < n)
    (hb : 0 < b) (ha : Squarefree a) (hnab : n = a * b ^ 2) :
    (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔
      ∀ p, Nat.Prime p → (p : ℤ) ≡ 3 [ZMOD 4] → ¬ p ∣ a :=
  sorry

/-- Exponent-form-to-divisibility-form bridge: for the square-free part `a` of `n = a * b ^ 2`,
the canonical prime-exponent condition of `Nat.eq_sq_add_sq_iff` implies that no prime
`p ≡ 3 (mod 4)` divides `a`. This is the factorization fact underlying the `←` direction of the
main entry. -/
theorem not_dvd_squarefreePart_of_even_padicValNat (n a b : ℕ) (hn : 0 < n)
    (ha : Squarefree a) (hnab : n = a * b^2)
    (h : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) :
    ∀ p, Nat.Prime p → p % 4 = 3 → ¬ p ∣ a :=
  sorry

end Nat

end

-- Canonical owners and tools cited by the source, recorded for reuse:
#check Nat.eq_sq_add_sq_iff
#check Nat.sq_mul_squarefree_of_pos
#check Nat.Prime.sq_add_sq
#check Nat.sq_add_sq_mul
#check Int.ModEq
