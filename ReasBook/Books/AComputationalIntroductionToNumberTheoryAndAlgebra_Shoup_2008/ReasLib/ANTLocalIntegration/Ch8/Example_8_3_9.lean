/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_8_CoinToss
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_3_8
public import Mathlib.Probability.Independence.Basic

/-!
# Example 8.3.9 (source Example 8.24): independent head indicators

In the `n`-toss coin experiment `T : CoinToss` of Example 8.1.8 (source Example 8.3.3), toss `i`
is described by the outcome coordinate `fun ω ↦ ω i`, and `Xᵢ` is the indicator variable of the
event `Aᵢ = {ω | ω i = BernoulliTrial.heads}` that toss `i` is heads. The mutual independence of
the family `{Xᵢ}_{i = 1}^{n}` follows from the independence of the product coordinates (Theorem
8.3.8, source Theorem 8.11) pushed forward through the componentwise indicator map.

The family is stated as the real-valued `indicator` of `Example_8_3_2` composed coordinatewise,
under the product law `law T = Measure.pi (fun _ ↦ tossLaw T)`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

namespace CoinToss

/-- Example 8.3.9: in the `n`-toss coin experiment `T`, let `Xᵢ` be the indicator variable of the
event `Aᵢ = {ω | ω i = BernoulliTrial.heads}` that toss `i` is heads, for `i = 1, …, n`. The
family `{Xᵢ}` is mutually independent, `iIndepFun (fun i ω ↦ indicator Aᵢ ω) (law T)`. -/
theorem iIndepFun_headIndicator (T : CoinToss) :
    iIndepFun (fun (i : Fin T.n) (ω : sampleSpace T) ↦
      indicator {ω' | ω' i = BernoulliTrial.heads} ω) (law T) := sorry

end CoinToss

end ProbabilityTheory
