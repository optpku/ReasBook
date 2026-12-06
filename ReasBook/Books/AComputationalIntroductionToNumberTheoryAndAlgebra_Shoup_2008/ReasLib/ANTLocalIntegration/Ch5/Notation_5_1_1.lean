/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Notation 5.1.1: asymptotic notation and the real-indexed prime counter π(x)

This item is the prose lead-in to Chebyshev's theorem (Theorem 5.1) in §5.1. It announces that
Chebyshev's theorem and many later results in the chapter are stated using the asymptotic notation
introduced in §3.1: big-O `f =O[atTop] g`, big-Ω `f =Ω g`, big-Θ `f =Θ[atTop] g`, little-o
`f =o[atTop] g`, and asymptotic equality `f ∼[atTop] g`, for real-valued functions of a real
variable defined for all sufficiently large `x`, with `g` eventually positive.

None of this notation is new here: every symbol has a canonical owner in mathlib as
`Asymptotics.IsBigO`, `Asymptotics.IsBigOWith`, `Asymptotics.IsLittleO`, `Asymptotics.IsEquivalent`,
and `Asymptotics.IsTheta`, the last with the scoped notation `f =Θ[l] g`. The labelled `#check`
block below records those owners; it introduces no alias and no chapter-local notation.

The one concrete object the chapter genuinely uses is the function `π(x)`, defined for a real
`x ≥ 0` as the number of primes up to and including `x` (for example `π 1 = 0`, `π 2 = 1`, and
`π 7.5 = 4`). Mathlib spells this reading of the canonical `Nat.primeCounting` as `π ⌊x⌋₊`; the
abbreviation `Nat.primeCountingReal` below names it once so that Theorem 5.1
(`π(x) = Θ(x / log x)`) and the later §5.1 results can consume it directly.
-/

-- Notation 5.1.1: the asymptotic notation introduced in §3.1 that this item announces is already
-- owned by mathlib in the `Asymptotics` namespace; these are the canonical owners of `=Θ`, `=O`,
-- `=o`, and `∼`, with `IsBigOWith` the explicit-constant form of big-O. No alias is introduced.
#check Asymptotics.IsTheta
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
#check Asymptotics.IsLittleO
#check Asymptotics.IsEquivalent

namespace Nat

@[expose] public section

/-- Notation 5.1.1: the real-indexed prime-counting function `π(x)`, the number of primes up to and
including the real number `x ≥ 0`, so `π 1 = 0`, `π 2 = 1`, and `π 7.5 = 4`. This is mathlib's
canonical prime count `Nat.primeCounting` read at `⌊x⌋₊`, the convention used throughout
`Mathlib.NumberTheory.Chebyshev`. It is the concrete object consumed by Chebyshev's theorem and the
later §5.1 results. -/
noncomputable abbrev primeCountingReal (x : ℝ) : ℕ := primeCounting ⌊x⌋₊

/-- The defining unfolding of `primeCountingReal`: the real-indexed prime count is mathlib's
`Nat.primeCounting` evaluated at the floor `⌊x⌋₊`, the bridge used to transport `Nat.primeCounting`
lemmas to the real-indexed surface. -/
theorem primeCountingReal_def (x : ℝ) : primeCountingReal x = primeCounting ⌊x⌋₊ :=
  sorry

end

end Nat
