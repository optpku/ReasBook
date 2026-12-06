/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.SmoothNumbers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_3_1_InputModel

/-!
# Remark 15.3.1: the shape of the prime factorization under the §15.3 standing assumptions

Shoup, §15.3 *An algorithm for factoring integers*. Fix the standing assumptions on the integer
`n > 1`: `n` is odd, `n` is not a perfect power, `n` is not prime, and `n` is not divisible by any
prime up to the smoothness parameter `y`. Remark 15.3.1 records that under these assumptions the
prime factorization of `n` has the displayed shape

> `n = q₁ ^ f₁ ⋯ q_w ^ f_w`

where `w > 1`, the `qᵢ` are distinct, odd primes each greater than `y`, and the `fᵢ` are positive
integers.

Translation. Mathlib owns the multiplicity function `Nat.factorization n : ℕ →₀ ℕ` as the canonical
owner of the prime factorization: its support is `n.primeFactors`, its value `n.factorization p` is
the exponent of `p`, and `Nat.prod_factorization_pow_eq_self` reconnects
`n.factorization.prod (· ^ ·)` to `n`. The source's `qᵢ` are therefore read as the elements `p` of
`n.factorization.support`, the
exponents `fᵢ` as `n.factorization p`, and the width `w` as `(n.factorization.support).card`. The
prose conditions "distinct, odd primes, each greater than `y`" become a single clause quantifying
over support membership. The 'not a perfect power' assumption mentions no object here and is left to
the standing-hypotheses item.
-/

public section

namespace Ch15

/-- Remark 15.3.1 (1): under the §15.3 standing assumptions on `n` and the smoothness parameter `y`,
the prime factorization of `n` uses more than one prime, so the source's width
`w = (n.factorization.support).card` satisfies `w > 1`. -/
theorem remark_15_3_1_width (n y : ℕ) (h : IsFactorInput n y) :
    1 < (n.factorization.support).card :=
  sorry

/-- Remark 15.3.1 (2): every prime `qᵢ` in the support of `n.factorization` is an odd prime greater
than the smoothness parameter `y`, and occurs with positive exponent `fᵢ`; distinctness is automatic
for support elements. -/
theorem remark_15_3_1_support (n y : ℕ) (h : IsFactorInput n y) :
    ∀ p ∈ n.factorization.support, p.Prime ∧ Odd p ∧ y < p ∧ 0 < n.factorization p :=
  sorry

/-- Remark 15.3.1 (3): the multiplicity function reproduces `n`, i.e.
`n.factorization.prod (· ^ ·) = n`, the source's displayed `n = q₁ ^ f₁ ⋯ q_w ^ f_w`. -/
theorem remark_15_3_1_reconstruction (n y : ℕ) (h : IsFactorInput n y) :
    n.factorization.prod (· ^ ·) = n :=
  sorry

-- Canonical owners reused by this item (checked, not redefined):
--   `@Nat.factorization`, `@Nat.prod_factorization_pow_eq_self`, `@Nat.support_factorization`,
--   `@Nat.Prime.factorization_pos_of_dvd`, `@Nat.factorization_eq_zero_of_not_dvd`,
--   `@Nat.Prime.odd_of_ne_two`.
#check @Nat.factorization
#check @Nat.prod_factorization_pow_eq_self
#check @Nat.support_factorization
#check @Nat.Prime.factorization_pos_of_dvd
#check @Nat.factorization_eq_zero_of_not_dvd
#check @Nat.Prime.odd_of_ne_two
#check @IsFactorInput
#check @isFactorInput_gt_one
#check @isFactorInput_odd
#check @isFactorInput_notPerfectPower
#check @isFactorInput_notPrime
#check @isFactorInput_yRough

end Ch15
