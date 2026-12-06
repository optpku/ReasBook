/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Example_5_10_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Chebyshev

/-!
# Exercise 5.5.2: the prime number theorem implies `ϑ(x) ∼ x`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.1 ("The prime number
theorem"), source Exercise 5.20 (item label "Exercise 5.5.2"): using the prime number theorem,
show that `ϑ(x) ∼ x`. The item label is preserved verbatim even though the source numbers the
exercise 5.20.

The book's `ϑ(x) = ∑_{p ≤ x} log p` is Chebyshev's theta function (source Definition 5.1.4),
which is mathlib's canonical `Chebyshev.theta`, the sum of `log p` over the primes `p ≤ x`. The
book's `∼` is the asymptotic equivalence of §3.1, owned by mathlib's canonical
`Asymptotics.IsEquivalent` with its scoped notation `~[atTop]` (`Ch5.Notation_5_1_1`). The source
prose "using the prime number theorem" makes the prime number theorem
(`Ch5.Theorem_5_5_1`, `Nat.primeCountingReal_isEquivalent`) a *proof input* to this exercise, not
a hypothesis of its statement, so it does not appear as a parameter, following the sibling
`Ch5.Exercise_5_5_3` convention.

The concrete mathematical content `θ(x) ∼ x` already has an owner, `Chebyshev.theta_isEquivalent`
in `Ch5.Example_5_10_1`. This item is therefore a thin source-facing specialization/bridge of that
existing owner rather than a new mathematical owner: the main theorem restates the equivalence
under the exercise label, and the companions expose its ratio-limit and one-sided order readings.
No new data, class, structure, instance, or notation is introduced. The main theorem and its
companions are Proposition-valued; their proofs are deferred to the refinement and proof stages,
so every body is exactly `:= sorry`.

## Canonical owners reused

-- The source's `ϑ` is mathlib's `Chebyshev.theta`, and the source's asymptotic equality `∼` is
-- `Asymptotics.IsEquivalent`, recorded by these canonical owners rather than by any new alias.
#check Chebyshev.theta
#check Chebyshev.theta_isEquivalent
-/

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace Chebyshev

/-- Exercise 5.5.2 (1) (Shoup, Exercise 5.20, §5.5.1): using the prime number theorem, Chebyshev's
theta function satisfies `ϑ(x) ∼ x`, the asymptotic equivalence `Chebyshev.theta ~[atTop] fun x ↦ x`
over mathlib's canonical `Chebyshev.theta` and `Asymptotics.IsEquivalent`. The book's `ϑ(x)` is the
sum of `log p` over the primes `p ≤ x` and the book's `∼` is the §3.1 asymptotic equality; the
prime number theorem is a proof input, not a hypothesis, so it is not a parameter. -/
theorem theta_isEquivalent_exercise : Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x) :=
  sorry

/-- Exercise 5.5.2 (2), ratio form: the asymptotic equivalence `ϑ(x) ∼ x` is the same as the
statement that the ratio `ϑ(x) / x` tends to `1`, the prose limit reading of the source's "is
asymptotically equal to". The quotient is written pointwise to keep the statement well-typed at
`x = 0`, where
`ϑ 0 = 0` also vanishes (the eventual-nonvanishing side condition is deferred to the proof
stage). -/
theorem theta_isEquivalent_exercise_tendsto_ratio :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  sorry

/-- Exercise 5.5.2 (3), iff bridge: the asymptotic equivalence `ϑ(x) ∼ x` holds exactly when the
ratio `ϑ(x) / x` tends to `1`, placing the source's "asymptotically equal" reading on the same
footing as the ratio limit through mathlib's `Asymptotics.isEquivalent_iff_tendsto_one`. As in the
ratio companion the quotient is written pointwise and the eventual-nonvanishing side condition is
deferred. -/
theorem theta_isEquivalent_exercise_iff_tendsto_ratio :
    (Chebyshev.theta ~[atTop] (fun x : ℝ ↦ x)) ↔
      Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) :=
  sorry

/-- Exercise 5.5.2 (4), upper-order projection: `ϑ(x) = O(x)`, i.e. `ϑ(x) ≤ C · x` for some
constant `C ≥ 0` and all sufficiently large `x`, the one-sided reading of the source's `ϑ(x) ∼ x`
in the direction used for upper bounds. -/
theorem theta_isEquivalent_exercise_isBigO :
    Chebyshev.theta =O[atTop] (fun x : ℝ ↦ x) :=
  sorry

/-- Exercise 5.5.2 (5), lower-order projection: `x = O(ϑ(x))`, the direction asserting that `ϑ`
is not asymptotically smaller than the identity, i.e. `x ≤ C · ϑ(x)` for some constant `C ≥ 0` and
all sufficiently large `x`. -/
theorem theta_isEquivalent_exercise_isBigO' :
    (fun x : ℝ ↦ x) =O[atTop] Chebyshev.theta :=
  sorry

end Chebyshev
