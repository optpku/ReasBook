/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Assumption 20.5.1: odd characteristic in Algorithm EDF

Source passage (Shoup, §20.5):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 553.


Here `p` is the prime characteristic and `q = p ^ n` (with `n ≥ 1`) the order of the finite field
over which Algorithm EDF runs. The standing hypothesis "`p > 2`" yields that both `p` and `q` are
odd; it is used by Eq. (20.5) and Theorem 20.8 of the chapter.
-/

public section

namespace FiniteFieldProblem

-- Assumption 20.5.1, canonical anchors: primality is `Nat.Prime`, parity is `Odd`.
#check @Nat.Prime
#check @Odd

/-- Assumption 20.5.1: in the odd-characteristic branch of Algorithm EDF, a prime characteristic
`p > 2` (which makes `p` odd) together with a finite field of order `q = p ^ n`, `n ≥ 1`, makes
`q` odd as well. -/
theorem assumption_20_5_1_odd (p n q : ℕ) (hn : 0 < n) (hq : q = p ^ n) (hp : p.Prime)
    (hgt : 2 < p) : Odd p ∧ Odd q := sorry

end FiniteFieldProblem
