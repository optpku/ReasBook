/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_PolynomialTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_4_Test
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Example_10_1_1_MillerRabin

/-!
# Remark 10.1.1: Miller–Rabin is fast and has small one-sided error (source §10.2)

The opening of §10.2 makes two claims about the Miller–Rabin test: it is *fast* (polynomial time)
in the input size, and it is *probabilistic*, so it may, with a small probability, make a mistake.

The procedure, its test set `L′ₙ = millerRabinSet n`, and the prime-input verdict
`millerRabin_isPrime` (a prime `n` always passes) are owned by `Ch10.millerRabin`,
`Ch10.millerRabinSet`, and `Ch10.millerRabin_isPrime`. The one-sided-error template is
`Ch10.OneSidedPrimalityTest`: its probability datum is the measure `passProb k` of the explicit
pass event `passEvent k` (not a bare real number), and the small composite error probability is
the deferred `Prop`-valued bound of Remark 10.1.4, to be supplied by a template whose test set is
`millerRabinSet` and whose procedure is `millerRabin`.

The "fast" clause is the chapter's growth class `Ch3.IsPolynomialTime` (Remark 3.3.5) read at the
input size `Nat.size n`; the actual execution time of the procedure on the call `n, k, αs` is
`Ch10.millerRabinStepCount n k αs` (Example 10.1.1). The source gives no cost formula, so no
specific polynomial is asserted here, and no new declaration carries the remark's prose.
-/

public section

open Ch10

/- Remark 10.1.1: the remark states no new object; both of its claims are anchored to existing
project owners. The procedure, test set and prime-input verdict of the Miller–Rabin test: -/
#check @Ch10.millerRabinSet
#check @Ch10.millerRabin
#check @Ch10.millerRabin_isPrime

/- The one-sided-error template of §10.2, with its error-probability datum `passProb k` as the
measure of the explicit pass event `passEvent k`, and its global error-constant bounds: -/
#check @Ch10.OneSidedPrimalityTest
#check @Ch10.OneSidedPrimalityTest.passEvent
#check @Ch10.OneSidedPrimalityTest.passProb

/- The "fast" claim: the chapter's polynomial-time growth class, applicable to the concrete
Miller–Rabin step count `Ch10.millerRabinStepCount n k αs` as a function of `Nat.size n`: -/
#check @Ch3.IsPolynomialTime
#check @Ch10.millerRabinAlgorithm
#check @Ch10.millerRabinStepCount
