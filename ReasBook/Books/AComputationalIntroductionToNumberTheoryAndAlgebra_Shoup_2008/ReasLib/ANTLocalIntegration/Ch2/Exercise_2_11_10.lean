/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_11_10_FareyDenominator

/-!
# Exercise 2.11.10 (Shoup, Exercise 2.56): the summatory totient via reduced denominators

Source: let `n` be a positive integer, put
`F n := { i / n ∈ ℚ : i = 0, …, n - 1 }`, and for each positive integer `d` put
`G d := { a / d ∈ ℚ : a ∈ ℤ, gcd (a, d) = 1 }`. Then

* (a) each `x ∈ F n` lies in `G d` for a unique positive divisor `d` of `n`;
* (b) for each positive divisor `d` of `n`,
  `F n ∩ G d = { a / d : a = 0, …, d - 1, gcd (a, d) = 1 }`;
* (c) consequently `∑_{d ∣ n} φ d = n`.

The concrete sets are owned by `Ch2.Exercise_2_11_10_FareyDenominator` as `Shoup.intervalFractions`,
`Shoup.reducedFractions`, and `Shoup.intervalPiece`, together with their membership lemmas.
A fraction of `F n` is represented by a numerator `i < n`; clause (a) states the unique reduced
pair `(d, a)` representing `i / n` over a positive divisor `d` of `n`. Clause (c) is the canonical
identity `Nat.sum_totient`.
-/

public section

/-! The canonical mathlib owner of the identity in `Exercise 2.11.10 (4)`. -/
#check @Nat.sum_totient

open Shoup

/-- Exercise 2.11.10 (1): for a positive integer `n` and `x = i / n ∈ F n`, there is a unique
pair `p = (d, a)` of natural numbers with `0 < p.1`, `p.1 ∣ n`, `p.2 < p.1`, `p.2.Coprime p.1`,
and `i / n = p.2 / p.1`. Uniqueness of `p` implies that its first component `p.1` is the source's
unique positive divisor `d` of `n` with `i / n ∈ G d`, since membership `i / n ∈ G d` is exactly
the existence of an integer numerator `a` coprime to `d` with `i / n = a / d`
(`Shoup.mem_reducedFractions`). -/
theorem existsUnique_reducedPair_of_mem_intervalFractions {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ p.1 ∣ n ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      (i : ℚ) / (n : ℚ) = (p.2 : ℚ) / (p.1 : ℚ) := sorry

/-- Exercise 2.11.10 (1) (existence): for a positive integer `n` and `x = i / n ∈ F n`, there is
a pair `p = (d, a)` with `0 < p.1`, `p.1 ∣ n`, `p.2 < p.1`, `p.2.Coprime p.1`, and
`i / n = p.2 / p.1`. -/
theorem exists_reducedPair_of_mem_intervalFractions {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    ∃ p : ℕ × ℕ, 0 < p.1 ∧ p.1 ∣ n ∧ p.2 < p.1 ∧ p.2.Coprime p.1 ∧
      (i : ℚ) / (n : ℚ) = (p.2 : ℚ) / (p.1 : ℚ) := sorry

/-! The foundation orientation of clause (b): `Shoup.intervalPiece_eq_inter`. -/
#check @Shoup.intervalPiece_eq_inter

/-- Exercise 2.11.10 (3): for a positive divisor `d` of `n`,
`F n ∩ G d = { a / d : a = 0, …, d - 1, gcd (a, d) = 1 }`, where `F n` is
`Shoup.intervalFractions n`, `G d` is `Shoup.reducedFractions d`, and the right-hand side is
`Shoup.intervalPiece d`. -/
theorem intervalFractions_inter_reducedFractions {n d : ℕ} (hd : 0 < d) (hdvd : d ∣ n) :
    intervalFractions n ∩ reducedFractions d = intervalPiece d := sorry

/-- Exercise 2.11.10 (4): using clauses (2) and (3), the pieces
`{ a / d : a = 0, …, d - 1, gcd (a, d) = 1 }` partition `F n` over the divisors `d ∣ n`, hence
`∑ d ∈ n.divisors, φ d = n` for every positive `n`; the canonical owner is `Nat.sum_totient`. -/
theorem sum_totient_divisors (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, d.totient = n := sorry

end
