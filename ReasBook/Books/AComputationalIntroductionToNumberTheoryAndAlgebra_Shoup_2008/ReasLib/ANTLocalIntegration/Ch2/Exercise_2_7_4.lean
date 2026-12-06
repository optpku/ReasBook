/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_7_4_Repunit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_7_4_Residue

/-!
# Exercise 2.7.4 (Shoup, Exercise 2.29): infinitely many repunits divisible by a prime

Source: let `p` be any prime other than `2` or `5`. Then `p` divides infinitely many of the
numbers `9, 99, 999, ...`.

Translation dictionary: the `n`-th number `9, 99, 999, ...` is `9 * Nat.repunit n`, where
`Nat.repunit n = (10 ^ n - 1) / 9 = 11...1` is the `n`-digit decimal repunit, with `n ≥ 1`;
"`p` divides" is `p ∣ 9 * Nat.repunit n`; and "infinitely many" is `Set.Infinite` of the set
of exponents. The prime `p` with `p ≠ 2` and
`p ≠ 5` makes `10` a unit modulo `p`, so Fermat's little theorem (Theorem 2.7.3,
`ZMod.fermat_pow_card`) gives `10 ^ (p - 1) = 1` in `ZMod p`; the residue bridge in
`Ch2.Exercise_2_7_4_Residue` then produces the infinite arithmetic progression of
exponents `n` divisible by `p - 1`.

Statements only; the proof body is `:= sorry`.
-/

public section

namespace Nat

/-- Exercise 2.7.4 (Shoup, Exercise 2.29): for every prime `p` other than `2` and `5`, the prime
`p` divides infinitely many of the repunits `9, 99, 999, ...`, i.e. `p ∣ 9 * repunit n` for
infinitely many `n ≥ 1`. -/
theorem infinite_dvd_repunit_of_prime_ne_two_five (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (h5 : p ≠ 5) : {n : ℕ | 1 ≤ n ∧ p ∣ 9 * repunit n}.Infinite :=
  sorry

/-- Every source numeral has the value 10^n−1, so the result also describes
the infinite subset of natural numbers themselves. -/
theorem infinite_divisible_nines_values (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    {x : ℕ | p ∣ x ∧ ∃ n : ℕ, 1 ≤ n ∧ x = 10^n - 1}.Infinite :=
  sorry

end Nat

end
