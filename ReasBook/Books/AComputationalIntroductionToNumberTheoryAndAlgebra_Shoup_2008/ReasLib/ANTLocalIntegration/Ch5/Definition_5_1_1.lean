/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Definition 5.1.1: the prime-counting function `π(x)` on the reals

Shoup's `π(x)` is defined for each real number `x ≥ 0` as the number of primes up to and including
`x`. The concrete owner of this real-indexed reading is the existing project abbreviation
`Nat.primeCountingReal x = Nat.primeCounting ⌊x⌋₊` in `Ch5/Notation_5_1_1.lean`, which in turn reads
mathlib's canonical prime count `Nat.primeCounting : ℕ → ℕ` at the floor `⌊x⌋₊`. No new owner is
introduced here; the labelled declaration below is the source-facing value statement, spelling out
"the number of primes up to and including `x`" through the finset `Nat.primesLE ⌊x⌋₊` of primes
`≤ ⌊x⌋₊`. The explicit values listed in the source (`π 1 = 0`, `π 2 = 1`, `π 7.5 = 4`) and the
step-function/monotonicity remark are recorded as named companion theorems.
-/

-- Definition 5.1.1: the real-indexed prime counter is the project owner `Nat.primeCountingReal`,
-- built on mathlib's canonical prime count `Nat.primeCounting`. No alias is introduced.
#check Nat.primeCountingReal
#check Nat.primeCounting

namespace Nat

@[expose] public section

/-- Definition 5.1.1: for every real number `x ≥ 0`, `π(x)` is the number of primes up to and
including `x`; here `Nat.primeCountingReal x` counts the primes `≤ ⌊x⌋₊`, matching `π(1) = 0`,
`π(2) = 1`, and `π(7.5) = 4`. -/
theorem primeCountingReal_eq_card_primesLE (x : ℝ) :
    primeCountingReal x = (primesLE ⌊x⌋₊).card :=
  sorry

/-- The source example `π(1) = 0`: there is no prime up to and including `1`. -/
theorem primeCountingReal_one : primeCountingReal 1 = 0 :=
  sorry

/-- The source example `π(2) = 1`: `2` is the only prime up to and including `2`. -/
theorem primeCountingReal_two : primeCountingReal 2 = 1 :=
  sorry

/-- The source example `π(7.5) = 4`: the primes up to and including `7.5` are `2, 3, 5, 7`. -/
theorem primeCountingReal_seven_point_five : primeCountingReal (7.5 : ℝ) = 4 :=
  sorry

/-- The source's step-function remark for `π`: `π` is monotone as a real-valued count. -/
theorem primeCountingReal_monotone : Monotone primeCountingReal :=
  sorry

end

end Nat
