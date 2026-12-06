/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Example_12_1_3_ResidueCriteria

/-!
# Example 12.1.3 (Shoup, §12.1 "The Legendre symbol"): primes modulo which `5` is a
quadratic residue

Source: "Let us characterize those primes `p` modulo which `5` is a quadratic residue." The
answer: since `5 ≡ 1 (mod 4)`, quadratic reciprocity gives `(5 | p) = (p | 5)`; the quadratic
residues modulo `5` are `±1`, so `5` is a quadratic residue modulo an odd prime `p` if and only if
`p ≡ ±1 (mod 5)`.

The labeled statement is `legendreSym.five_eq_one_iff_mod_five`
(`Ch12.Example_12_1_3_ResidueCriteria`):
`legendreSym p (5 : ℤ) = 1 ↔ p % 5 = 1 ∨ p % 5 = 4` for a prime `p ≠ 2`. The square-residue
reading is the companion `legendreSym.isSquare_five_iff_mod_five`.

Reused canonical owners for the two steps of the example (reciprocity for `5 ≡ 1 (mod 4)`, and the
Legendre-symbol/square equivalence): -/
#check legendreSym.five_eq_one_iff_mod_five
#check legendreSym.isSquare_five_iff_mod_five
#check legendreSym.quadratic_reciprocity_one_mod_four
#check legendreSym.eq_one_iff'
