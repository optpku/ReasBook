/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Exercise 5.1.3: the sum of `1 / log p` over primes `p ≤ x` is `Θ(x / (log x)²)`

Source (Shoup, §5.1, Exercise 5.3): show that `∑_{p ≤ x} 1 / log p = Θ(x / (log x)²)`, where
the sum runs over primes `p` up to `x` and `Θ` is the two-sided asymptotic order of §3.1.

This module is the reusable foundation of that result. The source datum is the summatory prime
function `∑_{p ≤ x} 1 / log p`, a real-valued function of `x` over the prime summand `1 / log p`.
Following the convention of `Mathlib.NumberTheory.Chebyshev` (where the prime sum `θ(x)` is
indexed over the real variable `x` through the finset `Nat.primesLE ⌊x⌋₊`), the sum is owned here
by the explicit definition `PrimeReciprocalLogSum.sumPrimeRecipLog`. It is a different function
from `Chebyshev.theta`, whose summand is `log p`, so it is not written with, or shadowed by, the
scoped `θ` notation.

The main theorem `sumPrimeRecipLog_isTheta` is the two-sided order statement from which the two
one-sided `Asymptotics.IsBigO` projections and the explicit-constant eventual estimate are read
off.
-/

@[expose] public section

open Filter
open scoped BigOperators

namespace PrimeReciprocalLogSum

/-- Exercise 5.1.3: the summatory prime function `∑_{p ≤ x} 1 / log p`, the sum of the
reciprocal logarithms of the primes `p` up to and including `x`. Following the convention of
`Mathlib.NumberTheory.Chebyshev`, the real index `x` selects the finet of primes
`Nat.primesLE ⌊x⌋₊`, so this reads as `∑ p ∈ primesLE ⌊x⌋₊, 1 / log p`. This concrete datum is the
object of the `Θ` estimate `sumPrimeRecipLog_isTheta`. -/
noncomputable def sumPrimeRecipLog (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / Real.log p

/-- The defining unfolding of `sumPrimeRecipLog`: the reciprocal-log prime sum is the explicit
finset sum `∑ p ∈ primesLE ⌊x⌋₊, 1 / log p`, the bridge used to transport lemmas about finset sums
over `Nat.primesLE` to the named summatory function. -/
theorem sumPrimeRecipLog_eq_sum_primesLE (x : ℝ) :
    sumPrimeRecipLog x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / Real.log p :=
  sorry

/-- Exercise 5.1.3: the sum `∑_{p ≤ x} 1 / log p` over primes `p` up to `x` satisfies
`∑_{p ≤ x} 1 / log p = Θ(x / (log x)²)`. The book's `Θ` is `Asymptotics.IsTheta`, so this reads
as `(fun x ↦ sumPrimeRecipLog x) =Θ[atTop] (fun x ↦ x / log x ^ 2)`. -/
theorem sumPrimeRecipLog_isTheta :
    Asymptotics.IsTheta atTop (fun x : ℝ ↦ sumPrimeRecipLog x)
      (fun x : ℝ ↦ x / Real.log x ^ 2) :=
  sorry

/-- Projection of Exercise 5.1.3 onto its upper-order half: the reciprocal-log prime sum is
`O(x / (log x)²)`, i.e. `∑_{p ≤ x} 1 / log p ≤ C · x / (log x)²` for some constant `C ≥ 0` and all
sufficiently large `x`. -/
theorem sumPrimeRecipLog_isBigO :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ sumPrimeRecipLog x)
      (fun x : ℝ ↦ x / Real.log x ^ 2) :=
  sorry

/-- Projection of Exercise 5.1.3 onto its lower-order half: `x / (log x)²` is
`O(∑_{p ≤ x} 1 / log p)`, the direction asserting that the reciprocal-log prime sum is not
asymptotically smaller than `x / (log x)²`. -/
theorem sumPrimeRecipLog_isBigO_of_div_log_sq :
    Asymptotics.IsBigO atTop (fun x : ℝ ↦ x / Real.log x ^ 2)
      (fun x : ℝ ↦ sumPrimeRecipLog x) :=
  sorry

/-- Exercise 5.1.3 in explicit-constant form: there is a positive real constant `C` with
`∑_{p ≤ x} 1 / log p ≤ C · x / (log x)²` for all sufficiently large `x`. This is the usable
numeric reading of the implicit-constant `O` estimate of `sumPrimeRecipLog_isBigO`. -/
theorem sumPrimeRecipLog_isBigOWith :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun x : ℝ ↦ sumPrimeRecipLog x)
        (fun x : ℝ ↦ x / Real.log x ^ 2) :=
  sorry

end PrimeReciprocalLogSum
