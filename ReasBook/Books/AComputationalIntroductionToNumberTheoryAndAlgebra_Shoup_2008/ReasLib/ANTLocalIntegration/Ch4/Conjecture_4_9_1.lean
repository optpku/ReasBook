/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Conjecture_4_9_1_Artin

/-!
# Conjecture 4.9.1 (Artin's conjecture on primitive roots)

Source passage (Shoup, §4.6.3, quoted after part (d) of Exercise 4.23):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 117.



The reusable owner `ArithmeticProgression.artinsConjecture` and the order / primitive-root
vocabulary live in `Ch4/Conjecture_4_9_1_Artin.lean`; this file holds the labeled source-facing
statements. The source's "multiplicative order `t - 1` modulo `t`" is rendered as the order of the
unit `d` in `(ZMod t)ˣ`.

The conjecture is *postulated*, not proved: `ArithmeticProgression.artinsConjecture` is an unproved
`Prop`. The labeled entry below therefore assumes that proposition as an explicit hypothesis rather
than asserting it, so downstream items can take Artin's conjecture as a named standing assumption
(cf. `Ch5/Exercise_5_8_3.lean`, which assumes Conjecture 5.22 the same way). No target-level `sorry`
proves the open conjecture.
-/

public section

namespace ArithmeticProgression.Artin

-- Conjecture 4.9.1 (Artin's conjecture on primitive roots): the whole-conjecture owner is exposed
-- as an assumable `Prop` (exported from `Ch4/Conjecture_4_9_1_Artin.lean`) rather than proved.
#check @ArithmeticProgression.artinsConjecture
#check @ArithmeticProgression.artinsConjecture_iff

/-- Conjecture 4.9.1 (1) (Artin's conjecture on primitive roots), per-`d` reading. Assuming
Artin's conjecture — supplied as the explicit hypothesis
`h_artin : ArithmeticProgression.artinsConjecture`, applied to `d` — for an integer `d` with
`d ≠ -1` and `d` not the square of an integer, the prime set `Artin.orderPrimes d` of primes `t`
giving `d` multiplicative order `t - 1` modulo `t` is infinite. Downstream items take this as the
conjecture instantiated at `d`. -/
theorem forD (h_artin : ArithmeticProgression.artinsConjecture)
    (d : ℤ) (h_neq : d ≠ -1) (h_not_sq : ¬ IsSquare d) : (orderPrimes d).Infinite :=
  sorry

/-- Conjecture 4.9.1 (2) (Artin's conjecture on primitive roots): the source's "for every integer
`d`, not equal to `-1` or to the square of an integer, there are infinitely many primes `t` with
`d` of multiplicative order `t - 1` modulo `t`", stated on the per-`d` prime set `orderPrimes`.
Assuming the conjecture supplies exactly this universal statement; `h_artin` is the unproved
`Prop` `ArithmeticProgression.artinsConjecture`. -/
theorem forAllD (h_artin : ArithmeticProgression.artinsConjecture) :
    ∀ d : ℤ, d ≠ -1 → ¬ IsSquare d → (orderPrimes d).Infinite :=
  sorry

end ArithmeticProgression.Artin

end

/- Anchor checks for the reusable owner and vocabulary this item exposes. -/
#check @ArithmeticProgression.artinsConjecture
#check @ArithmeticProgression.Artin.orderPrimes
#check @ArithmeticProgression.artinUnit

/- Canonical-reuse check for the primitive-root vocabulary: mathlib's `IsPrimitiveRoot.iff_orderOf`
already states `IsPrimitiveRoot ζ k ↔ orderOf ζ = k`, so no bespoke bridge is needed here. -/
#check @IsPrimitiveRoot.iff_orderOf
