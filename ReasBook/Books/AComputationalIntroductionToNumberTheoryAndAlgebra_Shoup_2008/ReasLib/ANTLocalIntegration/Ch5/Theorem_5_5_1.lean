/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.Chebyshev

/-!
# Theorem 5.5.1: the prime number theorem

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.1
("The prime number theorem"), source heading Theorem 5.14: the prime-counting function satisfies
`π(x) ∼ x / log x`, that is `π(x) / (x / log x) → 1` as `x → ∞`. The item label "Theorem 5.5.1"
is preserved verbatim even though the source heading reads "Theorem 5.14".

The concrete count `π(x)` is owned by the chapter's real-indexed prime count
`Nat.primeCountingReal` in `Ch5.Notation_5_1_1`, the reading `Nat.primeCounting ⌊x⌋₊` used
throughout §5. The asymptotic equivalence `∼` is mathlib's canonical
`Asymptotics.IsEquivalent` with its scoped notation `~[atTop]`, the same vocabulary used by the
neighbouring §5.5 asymptotics. No new mathematical data, class, or notation is introduced here:
the statement is the source prose read directly against those existing owners.
-/

-- Theorem 5.5.1: the reused canonical owners of the asymptotic equivalence and of the
-- real-indexed prime count `π(x)`.
#check Asymptotics.IsEquivalent
#check Nat.primeCountingReal

namespace Nat

@[expose] public section

open Filter
open scoped Asymptotics

/-- Theorem 5.5.1 (Shoup, Theorem 5.14, §5.5.1, the prime number theorem): the prime-counting
function is asymptotically equivalent to `x / log x`, that is `π(x) ∼ x / log x` as `x → ∞`, where
`π(x)` is the real-indexed prime count `Nat.primeCountingReal` and `log` is `Real.log`. The scoped
notation `~[atTop]` is mathlib's `Asymptotics.IsEquivalent`. -/
theorem primeCountingReal_isEquivalent :
    (fun x : ℝ ↦ (primeCountingReal x : ℝ)) ~[atTop] (fun x : ℝ ↦ x / Real.log x) :=
  sorry

end

end Nat
