/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_9
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_9
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4
public import Mathlib.Probability.Independence.Basic

/-!
# Example 8.3.8 (source Example 8.23): independent indicators of tosses and agreements

In the fair three-toss coin experiment `fairThree` of Example 8.2.9 (source Example 8.15), the
random variable `X i` for `i : Fin fairThree.n` is the indicator of the head event
`headEvent fairThree i` that toss `i` comes up heads. The three random variables `X_1, X_2, X_3`
are mutually independent.

The random variable `Y_k` for `k : Fin 3` is the indicator of `agreementFamily fairThree rfl k`,
whose values at `0, 1, 2` are the agreement events `B_12`, `B_13`, `B_23` that the corresponding
two tosses agree. The family `Y_12, Y_13, Y_23` is pairwise independent but not mutually
independent.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

namespace CoinToss

/-- Example 8.3.8 (1): the indicator variables `X_i` of the head events `A_i` of the fair
three-toss experiment form a mutually independent family of random variables,
`iIndepFun (fun i ω ↦ indicator (headEvent fairThree i) ω) (law fairThree)`. -/
theorem example_8_3_8_headIndicators_iIndepFun :
    iIndepFun (fun (i : Fin fairThree.n) (ω : sampleSpace fairThree) ↦
      indicator (headEvent fairThree i) ω) (law fairThree) := sorry

/-- Example 8.3.8 (2): the indicators `Y_12, Y_13, Y_23` of the agreement events
`B_12, B_13, B_23`, enumerated by `agreementFamily fairThree rfl`, are pairwise independent
random variables: for distinct `k l : Fin 3`, the indicators of
`agreementFamily fairThree rfl k` and `agreementFamily fairThree rfl l` are independent. -/
theorem example_8_3_8_agreementIndicators_pairwiseIndependent (k l : Fin 3) (hkl : k ≠ l) :
    IndepFun (fun ω : sampleSpace fairThree ↦ indicator (agreementFamily fairThree rfl k) ω)
      (fun ω : sampleSpace fairThree ↦ indicator (agreementFamily fairThree rfl l) ω)
      (law fairThree) := sorry

/-- Example 8.3.8 (3): the indicator variables `Y_12, Y_13, Y_23` of the agreement events, as
enumerated by `agreementFamily fairThree rfl`, are not mutually independent:
`¬ iIndepFun (fun k ω ↦ indicator (agreementFamily fairThree rfl k) ω) (law fairThree)`. -/
theorem example_8_3_8_agreementIndicators_not_iIndepFun :
    ¬ iIndepFun (fun (k : Fin 3) (ω : sampleSpace fairThree) ↦
      indicator (agreementFamily fairThree rfl k) ω) (law fairThree) := sorry

end CoinToss

end ProbabilityTheory
