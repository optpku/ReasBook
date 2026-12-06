/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Example_12_1_2_ModResidue

/-!
# Example 12.1.2 (Shoup, §12.1 "The Legendre symbol"): primes modulo which `3` is a quadratic
residue

Source: "Let us characterize those primes `p` modulo which `3` is a quadratic residue. Since
`3 ≢ 1 (mod 4)`, we must be careful in our application of the law of quadratic reciprocity."
First, if `p ≡ 1 (mod 4)` then `(3 | p) = (p | 3)`, so `3` is a quadratic residue modulo `p` iff
`p ≡ 1 (mod 3)`. Second, if `p ≢ 1 (mod 4)` then `(3 | p) = -(p | 3)`, so `3` is a quadratic
residue modulo `p` iff `p ≡ -1 (mod 3)`. Put together: `3` is a quadratic residue modulo `p` iff
`p ≡ 1 (mod 4)` and `p ≡ 1 (mod 3)`, or `p ≡ -1 (mod 4)` and `p ≡ -1 (mod 3)`. By the Chinese
remainder theorem this is `p ≡ ±1 (mod 12)`.

The labeled entries below rest on the imported foundation theorem
`legendreSym.mod_twelve_three_eq_one_iff` and the mod-`4q` criterion
`legendreSym.mod_four_mul_prime_eq_one_iff`. The Chinese-remainder restatement is
`legendreSym.mod_twelve_three_crt_iff` (helper) and the square-residue reading is
`legendreSym.mod_twelve_three_isSquare_iff`, both in the sibling module
`Ch12/Example_12_1_2_ModResidue.lean`. The source's generalization to a prime `q ≡ -1 (mod 4)`
is restated as `legendreSym.example_twelve_one_two_generalization`, with `p` in the classes
`p % 4 = 1 ∧ p % q = 1` and `p % 4 = 3 ∧ p % q = 2` modulo `4q`.
-/

public section

namespace legendreSym

/-- Example 12.1.2 (1): for an odd prime `p`, `3` is a quadratic residue modulo `p`,
i.e. `legendreSym p (3 : ℤ) = 1`, if and only if `p ≡ ±1 (mod 12)`. -/
theorem example_twelve_one_two_mod_twelve {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (3 : ℤ) = 1 ↔ p % 12 = 1 ∨ p % 12 = 11 :=
  mod_twelve_three_eq_one_iff hp

/-- Example 12.1.2 (2): square-residue reading of the same criterion: `3 : ZMod p` is a square if
and only if `p ≡ ±1 (mod 12)`, with the boundary case `p = 3` where `3 ≡ 0`. -/
theorem example_twelve_one_two_isSquare {p : ℕ} [Fact p.Prime] :
    IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 ∨ p = 3 ∨ p = 2 :=
  mod_twelve_three_isSquare_iff

/-- Example 12.1.2 (3): first case of the source, `p ≡ 1 (mod 4)`; quadratic reciprocity gives
`(3 | p) = (p | 3)`, so `3` is a residue modulo `p` exactly when `p` is a square modulo `3`,
i.e. `p ≡ 1 (mod 3)`. -/
theorem example_twelve_one_two_case_one_mod_four {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1)
    (h3 : p % 3 ≠ 0) :
    legendreSym p (3 : ℤ) = 1 ↔ p % 3 = 1 :=
  sorry

/-- Example 12.1.2 (4): second case of the source, `p ≢ 1 (mod 4)`; quadratic reciprocity gives
`(3 | p) = -(p | 3)`, so `3` is a residue modulo `p` exactly when `p` is a nonsquare modulo `3`,
i.e. `p ≡ -1 (mod 3)`, encoded as `p % 3 = 2`. -/
theorem example_twelve_one_two_case_three_mod_four {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2)
    (h4 : p % 4 ≠ 1) (h3 : p % 3 ≠ 0) :
    legendreSym p (3 : ℤ) = 1 ↔ p % 3 = 2 :=
  sorry

/-- Example 12.1.2 (5): the source's displayed consolidated criterion before passing to classes
modulo `12`: `(3 | p) = 1` if and only if `(p ≡ 1 mod 4 and p ≡ 1 mod 3)` or
`(p ≡ -1 mod 4 and p ≡ -1 mod 3)`. -/
theorem example_twelve_one_two_class_criterion {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h3 : p % 3 ≠ 0) :
    legendreSym p (3 : ℤ) = 1 ↔
      (p % 4 = 1 ∧ p % 3 = 1) ∨ (p % 4 = 3 ∧ p % 3 = 2) :=
  sorry

/-- Example 12.1.2 (6): the source's "obviously generalizes" remark. For primes `p` and `q` with
`q ≡ -1 (mod 4)` (that is `q % 4 = 3`) and for distinct primes `p ≠ q`, `q` is a quadratic
residue modulo `p` if and only if
`p ≡ 1 (mod 4)` and `p` is a square modulo `q`, or `p ≡ -1 (mod 4)` and `p` is a nonsquare modulo
`q` (encoded as `p % q = 2`); these are the classes of `p` modulo `4q`. -/
theorem example_twelve_one_two_generalization {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq : q % 4 = 3) (hpq : p ≠ q) :
    legendreSym p (q : ℤ) = 1 ↔
      (p % 4 = 1 ∧ IsSquare (p : ZMod q)) ∨
      (p % 4 = 3 ∧ ¬ IsSquare (p : ZMod q)) :=
  mod_four_mul_prime_eq_one_iff hp2 hq hpq

end legendreSym

end

-- Reused canonical owners: the Legendre symbol, its value-one/square equivalence, the two mod-4
-- cases of quadratic reciprocity, the mod-4 values of the character `χ₄`, and the mod-4
-- square criteria for `ZMod`.
#check legendreSym
#check legendreSym.eq_one_iff'
#check legendreSym.eq_zero_iff
#check legendreSym.quadratic_reciprocity_one_mod_four
#check legendreSym.quadratic_reciprocity_three_mod_four
#check ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
#check ZMod.χ₄_nat_one_mod_four
#check ZMod.χ₄_nat_three_mod_four
