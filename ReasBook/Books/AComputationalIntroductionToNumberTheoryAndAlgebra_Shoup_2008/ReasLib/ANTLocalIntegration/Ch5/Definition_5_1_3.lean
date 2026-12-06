/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1

/-!
# Definition 5.1.3: the prime count `π` is defined over the reals

Shoup's §5.1 passage (labeled Definition 5.1.3 by the pipeline) remarks that it might seem more
natural to define the prime count `π(x)` only on the integers, but that it is the tradition to
define it over the real numbers. No new object is introduced: the real-indexed prime count already
has its canonical owner `Nat.primeCountingReal x = Nat.primeCounting ⌊x⌋₊` in
`Ch5/Notation_5_1_1.lean`, which reads mathlib's `Nat.primeCounting` at the floor. The labelled
declaration below records the source content as a bridge: the real definition agrees with the
integer count at every natural input, so the real-domain convention is compatible with — and not a
competing alternative to — the integer-indexed count. This is the concrete technical payoff of
defining `π` on `ℝ`.
-/

-- Definition 5.1.3 (1): the real-indexed prime count is the project owner
-- `Nat.primeCountingReal`, which reads mathlib's canonical prime count `Nat.primeCounting`; no new
-- alias is introduced. The unfolding of the real definition is the existing
-- `Nat.primeCountingReal_def`.
#check Nat.primeCounting
#check Nat.primeCountingReal
#check Nat.primeCountingReal_def

namespace Nat

@[expose] public section

/-- Definition 5.1.3: the tradition is to define the prime count `π` over the real numbers, and
this real definition restricts to mathlib's integer count at natural inputs:
`π(n) = Nat.primeCountingReal (n : ℝ) = Nat.primeCounting n`. Reading `π` on `ℝ` therefore loses
nothing at integer arguments, which is the concrete technical benefit of the real-domain convention
over defining `π` only on `ℤ` or `ℕ`. The explicit floor formula `primeCountingReal x =
primeCounting ⌊x⌋₊` is the existing `Nat.primeCountingReal_def`, recorded in the `#check` block
above rather than restated here. -/
theorem primeCountingReal_natCast (n : ℕ) : primeCountingReal (n : ℝ) = primeCounting n :=
  sorry

end

end Nat
