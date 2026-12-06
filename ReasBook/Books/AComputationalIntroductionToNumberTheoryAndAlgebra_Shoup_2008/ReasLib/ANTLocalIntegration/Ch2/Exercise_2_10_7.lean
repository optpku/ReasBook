/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_10_7_QuadraticResidue
public import Mathlib.NumberTheory.SumTwoSquares

/-!
# Exercise 2.10.7 (Shoup, Exercise 2.39): quadratic residues modulo `n` and its prime factors

Source: let `n` be an odd positive integer, and let `a` be any integer. Then `a` is a quadratic
residue modulo `n` if and only if `a` is a quadratic residue modulo `p` for each prime `p ∣ n`.

Translation dictionary: "`a` is a quadratic residue modulo `n`" is the project-wide predicate
`ZMod.QuadraticResidue n a` (`Ch2/Proposition_2_8_1.lean`), definitionally the residue-ring form
`IsSquare (a : ZMod n)`; "for each prime `p ∣ n`" is the quantifier `∀ p ∈ n.primeFactors`, the
prime-divisor finset `Nat.primeFactors` (each of whose members is prime by `Nat.mem_primeFactors`);
and the oddness hypothesis is the explicit `Odd n`.

The reusable general-`a` square-preservation theory (the divisibility restriction
`ZMod.isSquare_intCast_of_dvd`, the Chinese-remainder combination `ZMod.isSquare_intCast_mul`, the
iff `ZMod.isSquare_intCast_iff`, and the witness form
`ZMod.exists_intCast_sq_eq_of_isSquare_intCast`) lives in the item-owned module
`Ch2.Exercise_2_10_7_QuadraticResidue`; the labeled entries below are the thin source-facing
criterion and its two directed clauses.

Statements only; every proof body is `:= sorry`.
-/

public section

namespace ZMod

/-- Exercise 2.10.7 (1): for an odd positive integer `n` and any integer `a`, `a` is a quadratic
residue modulo `n` if and only if `a` is a quadratic residue modulo `p` for every prime `p ∣ n`.
This is the main labeled statement, combining the necessity direction
`ZMod.isQuadraticResidueOn_forall_primeFactors_of` (via `ZMod.isSquare_intCast_of_dvd`) and the
sufficiency direction `ZMod.isQuadraticResidueOn_of_forall_primeFactors` (via the Chinese remainder
isomorphism `ZMod.chineseRemainder`). -/
theorem isQuadraticResidueOn_iff_forall_primeFactors {n : ℕ} (hn : Odd n) {a : ℤ} :
    ZMod.QuadraticResidue n a ↔ ∀ p ∈ n.primeFactors, ZMod.QuadraticResidue p a :=
  sorry

/-- Exercise 2.10.7 (2), sufficiency ("if"): if `a` is a quadratic residue modulo `p` for every
prime `p ∣ n`, then `a` is a quadratic residue modulo the odd positive integer `n`. The square
roots modulo the prime factors are recombined through the Chinese remainder isomorphism
`ZMod.chineseRemainder`, and repeated use of a prime-power factorization supplies the root modulo
`n`. -/
theorem isQuadraticResidueOn_of_forall_primeFactors {n : ℕ} (hn : Odd n) {a : ℤ}
    (h : ∀ p ∈ n.primeFactors, ZMod.QuadraticResidue p a) :
    ZMod.QuadraticResidue n a :=
  sorry

/-- Exercise 2.10.7 (3), necessity ("only if"): if `n` is an odd positive integer and `a` is a
quadratic residue modulo `n`, then `a` is a quadratic residue modulo each prime `p ∣ n`. Each prime
factor divides `n`, so the residue ring reduction `ZMod.castHom` (`ZMod.isSquare_intCast_of_dvd`)
carries the square from `ZMod n` to `ZMod p`. -/
theorem isQuadraticResidueOn_forall_primeFactors_of {n : ℕ} (hn : Odd n) {a : ℤ}
    (h : ZMod.QuadraticResidue n a) :
    ∀ p ∈ n.primeFactors, ZMod.QuadraticResidue p a :=
  sorry

end ZMod

end

/-! Canonical owners and tools cited by the source, recorded for reuse:

* `ZMod.isSquare_neg_one_of_dvd` — the `-1`-specialized divisibility restriction whose proof
  pattern (`ZMod.castHom` + `IsSquare.map`) is mirrored for general `a` by
  `ZMod.isSquare_intCast_of_dvd`.
* `ZMod.isSquare_neg_one_mul` — the `-1`-specialized Chinese-remainder combination, mirrored for
  general `a` by `ZMod.isSquare_intCast_mul`.
* `ZMod.chineseRemainder` — the ring isomorphism `ZMod (m * n) ≃+* ZMod m × ZMod n` for coprime
  `m`, `n`, the recombination tool behind the sufficiency direction.
* `Nat.modEq_and_modEq_iff_modEq_mul` — `a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD m * n]` for
  coprime `m`, `n`.
* `Nat.primeFactors` / `Nat.mem_primeFactors` — the prime-divisor finset and its membership
  characterization `p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0`. -/

#check ZMod.isSquare_neg_one_of_dvd
#check ZMod.isSquare_neg_one_mul
#check ZMod.chineseRemainder
#check Nat.modEq_and_modEq_iff_modEq_mul
