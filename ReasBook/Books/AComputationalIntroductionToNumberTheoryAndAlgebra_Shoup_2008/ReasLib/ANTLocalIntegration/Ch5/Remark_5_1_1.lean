/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1

/-!
# Remark 5.1.1: measuring prime density by counting primes up to a real bound

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 122.







-/

-- Remark 5.1.1: measuring the density of primes by counting primes up to a real bound `x` is the
-- real-indexed prime count `Nat.primeCountingReal`, read off mathlib's canonical
-- `Nat.primeCounting`.
-- No alias or chapter-local notation is introduced.
#check Nat.primeCounting
#check Nat.primeCountingReal

namespace Nat

@[expose] public section

/-- Remark 5.1.1: the convention that the density of primes is measured by counting the primes up to
a real bound `x`. The real-indexed count is `Nat.primeCountingReal x = Nat.primeCounting ⌊x⌋₊`, the
number of primes up to and including `x`, so the convention agrees with the integer count at the
floor and gives the source's illustrative values `π(1) = 0`, `π(2) = 1`, and `π(7.5) = 4`. -/
theorem primeCountingReal_real_bound_convention (x : ℝ) :
    primeCountingReal x = primeCounting ⌊x⌋₊ ∧
      primeCountingReal 1 = 0 ∧
        primeCountingReal 2 = 1 ∧ primeCountingReal (7.5 : ℝ) = 4 :=
  sorry

end

end Nat
