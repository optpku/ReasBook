/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_9_1_SophieGermainCounting

/-!
# Notation 5.9.1: the Sophie Germain prime count `π*(x)`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.5 introduces the counting
function `π*(x)` for the number of Sophie Germain primes up to `x`, the quantity consumed by
Conjecture 5.9.2 (`π*(x) ∼ C · x / (log x)^2`).

The notion "Sophie Germain prime" is already owned by the prerequisite Definition 5.9.1 as the
predicate `Nat.SophieGermainPrime`, and this item introduces no alias for it. The count itself is
the concrete reusable owner `Nat.sophieGermainCounting` (with its real-indexed view
`Nat.sophieGermainCountingReal`), defined in `Ch5.Notation_5_9_1_SophieGermainCounting`; the
labelled entry below records the source's reading of `π*(x)` as that owner.
-/

open scoped Nat.Prime

namespace Nat

@[expose] public section

/-- Notation 5.9.1: `π*(x)` denotes the number of Sophie Germain primes up to `x`, i.e. the
cardinality of the Sophie Germain primes `≤ x`, obtained by filtering the canonical `Nat.primesLE`
threshold with the Definition 5.9.1 predicate `Nat.SophieGermainPrime`. The real argument `x` is
read through the floor convention `⌊x⌋₊`, so this is the source-facing surface of
`Nat.sophieGermainCountingReal` consumed by Conjecture 5.9.2. -/
theorem sophieGermainCountingReal_eq_card (x : ℝ) :
    sophieGermainCountingReal x = (sophieGermainPrimesLE ⌊x⌋₊).card :=
  sorry

end

end Nat

-- Source record for Notation 5.9.1: Definition 5.9.1 owns the predicate
-- `Nat.SophieGermainPrime`, and `Nat.sophieGermainCountingReal` is the real-indexed `π*(x)`
-- whose source-facing bridge is the labelled theorem above.
#check Nat.SophieGermainPrime
#check Nat.sophieGermainCountingReal
