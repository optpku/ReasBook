/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Definition 12.1.1 (Shoup, §12.1 "The Legendre symbol")

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 360.



Translation dictionary: the integer-valued symbol `(a | p)` is mathlib's total function
`legendreSym p a : ℤ` (with `p : ℕ` and `[Fact p.Prime]`), and "`a` is a quadratic residue
modulo `p`" is `IsSquare (a : ZMod p)`. The source's `gcd (a, p) = 1` is the case
`(a : ZMod p) ≠ 0`, i.e. `¬ p ∣ a`; oddness of `p` is not needed for the definition and
reappears in Theorem 12.1. The three value clauses are mathlib's `legendreSym.eq_zero_iff`,
`legendreSym.eq_one_iff`, `legendreSym.eq_neg_one_iff`, and `legendreSym.eq_one_or_neg_one`;
the Euler-criterion congruence is `legendreSym.eq_pow`. The completeness clause is
`legendreSym.eq_zero_iff`, namely `legendreSym p a = 0 ↔ (a : ZMod p) = 0`, whose right-hand
side is equivalent to `p ∣ a`.
-/

/-! Definition 12.1.1: the Legendre symbol `(a | p) = legendreSym p a` for `p : ℕ` prime and
`a : ℤ`, together with its source value clauses: zero exactly when `p ∣ a`, one exactly on the
nonzero quadratic residues (characterized by `IsSquare (a : ZMod p)`), minus one exactly on the
nonzero nonresidues, and `±1` whenever `p ∤ a`. -/
#check legendreSym
#check legendreSym.eq_zero_iff
#check legendreSym.eq_one_iff
#check legendreSym.eq_neg_one_iff
#check legendreSym.eq_one_or_neg_one
#check legendreSym.eq_pow
