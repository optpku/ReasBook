/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SumTwoSquares
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidue.NegOne
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_10_3_Thue

/-!
# Remark 2.10.3: from `-1` a quadratic residue to primes as sums of two squares

Source (Shoup, §2.8.4 "Square roots of `-1` modulo `p`"): the fact that `-1` is a quadratic
residue modulo primes `p ≡ 1 (mod 4)` can be used to prove Fermat's theorem that such primes may be
written as the sum of two squares. The remark announces no new lemma of its own; to carry out the
argument one first needs the technical lemma following it, namely Thue's lemma (Theorem 2.33 of the
source, item `Theorem 2.10.3` here).

The two conclusions of the remark are stated below as atomic bridge theorems: the residue fact
`IsSquare (-1 : ZMod p)` for a prime `p` with `p % 4 = 1`, and the sum-of-two-squares conclusion
`∃ x y : ℕ, p = x ^ 2 + y ^ 2` for the same primes. Both are specializations of existing owners —
the residue criterion `ZMod.exists_sq_eq_neg_one_iff` (together with the repository's
`ZMod.isSquare_neg_one_of_mod_four_eq_one`) and mathlib's
`Nat.eq_sq_add_sq_of_isSquare_mod_neg_one` — so this item introduces no primitive data.
-/

public section

namespace ZMod

/-- Remark 2.10.3 (1): if `p` is a prime with `p ≡ 1 (mod 4)`, then `-1` is a quadratic residue
modulo `p`, i.e. `-1` is a square in `ZMod p`. This is the residue fact the remark starts from. -/
theorem isSquare_neg_one_of_modFourEqOne_of_prime {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    IsSquare (-1 : ZMod p) :=
  sorry

/-- Remark 2.10.3 (2): if `p` is a prime with `p ≡ 1 (mod 4)`, then `p` is a sum of two squares of
natural numbers, the conclusion of Fermat's theorem cited by the remark, obtained by feeding the
residue fact into `Nat.eq_sq_add_sq_of_isSquare_mod_neg_one`. -/
theorem prime_eq_sq_add_sq_of_modFourEqOne {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ x y : ℕ, p = x ^ 2 + y ^ 2 :=
  sorry

end ZMod

/-! Canonical owners cited by this remark, recorded for reuse:

* `ZMod.exists_sq_eq_neg_one_iff` — `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`.
* `ZMod.isSquare_neg_one_of_mod_four_eq_one` — repository owner of the residue fact
  (`p % 4 = 1 ⟹ IsSquare (-1 : ZMod p)`).
* `Nat.eq_sq_add_sq_of_isSquare_mod_neg_one` — for any `n`, a square root of `-1` modulo `n` gives
  `∃ x y : ℕ, n = x ^ 2 + y ^ 2`.
* `Nat.Prime.sq_add_sq` — the prime sum-of-two-squares form, owned by the follow-on item.
* `Int.exists_thue` — Thue's lemma (item `Ch2.Theorem_2_10_3_Thue`), the technical lemma needed
  first. -/

#check ZMod.exists_sq_eq_neg_one_iff
#check ZMod.isSquare_neg_one_of_mod_four_eq_one
#check Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
#check Nat.Prime.sq_add_sq
#check Int.exists_thue
