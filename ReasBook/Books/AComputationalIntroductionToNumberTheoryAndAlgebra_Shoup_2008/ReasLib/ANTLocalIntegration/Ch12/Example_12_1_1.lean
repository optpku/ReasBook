/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Example_12_1_3_ResidueCriteria

/-!
# Example 12.1.1 (Shoup, §12.1 "The Legendre symbol"): primes modulo which `5` is a
quadratic residue

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 361.






Translation dictionary: the Legendre symbol `(5 | p)` is `legendreSym p 5`, and `p ≡ ±1 (mod 5)` is
the disjunction `p % 5 = 1 ∨ p % 5 = 4`; "`p` is an odd prime" is `[Fact p.Prime]` with `p ≠ 2`.
-/

public section

namespace legendreSym

/-- Generalization stated in Example 12.1.1: when `q ≡ 1 (mod 4)` is prime and `p ≠ q` is prime,
`legendreSym q p = 1 ↔ IsSquare (p : ZMod q)`, the square-level form of `(p | q) = 1`. -/
theorem eq_one_iff_mod_eq_one_of_isSquare {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq : q % 4 = 1) (hpq : p ≠ q) :
    legendreSym p q = 1 ↔ IsSquare (p : ZMod q) :=
  sorry

/-- Example 12.1, with its concrete classes modulo five. -/
theorem five_quadratic_residue_criterion {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p 5 = 1 ↔ p % 5 = 1 ∨ p % 5 = 4 := five_eq_one_iff_mod_five hp2

end legendreSym

/-!
Reused canonical owners for the two steps of the example (reciprocity for `5 ≡ 1 (mod 4)`, and the
Legendre-symbol/square equivalence), plus the square-level analogue `IsSquare (5 : ZMod p) ↔
IsSquare (p : ZMod 5)` whose hypotheses differ from the source statement.
-/
#check legendreSym.quadratic_reciprocity_one_mod_four
#check legendreSym.eq_one_iff'
#check ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
