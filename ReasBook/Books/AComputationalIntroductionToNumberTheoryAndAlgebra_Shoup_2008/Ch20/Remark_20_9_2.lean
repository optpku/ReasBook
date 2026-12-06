/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Theorem_21_3_4_AksProcedure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_9_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_3_5_PolynomialTime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_5_1_ProbabilisticPrimality
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1

/-!
# Remark 20.9.2: the AKS result has no practical significance yet

Source remark (Shoup, §21, opening of "Deterministic primality testing"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 566.





This is editorial commentary, not a mathematical proposition: it compares "much more efficient"
and an "incredibly small" probability without a cost formula, error formula, or comparison metric.
The two objects it contrasts already have canonical project owners, so this item introduces no new
declaration and records no quantitative efficiency or error claim.

* Deterministic side: the AKS procedure `AKS.aks : ℕ → Bool` of §21.2, and the bundled
  polynomial-time primality test `AlgorithmAKS` of `Remark 20.9.1`, whose cost vocabulary is the
  chapter's growth class `Ch3.IsPolynomialTime` read at the bit length `Nat.size n`.
* Probabilistic side: the §9 owner `ProbabilisticPrimalityTest Ω`, a test over a sample space
  with an execution probability measure `P`, an error parameter `ε`, and one-sided error laws;
  the Miller–Rabin procedure `Ch10.millerRabin` of Chapter 10, with the prime-input verdict
  `Ch10.millerRabin_isPrime`.
-/

public section

/- Remark 20.9.2: the remark states no new object; both sides of its comparison are anchored to
existing project owners. The deterministic AKS side, with its polynomial-time cost class: -/
#check @AKS.aks
#check @AlgorithmAKS
#check @Ch3.IsPolynomialTime

/- The probabilistic side, with the §9 sample-space owner and the Miller–Rabin procedure of
Chapter 10: -/
#check @ProbabilisticPrimalityTest
#check @Ch10.millerRabin
#check @Ch10.millerRabin_isPrime
