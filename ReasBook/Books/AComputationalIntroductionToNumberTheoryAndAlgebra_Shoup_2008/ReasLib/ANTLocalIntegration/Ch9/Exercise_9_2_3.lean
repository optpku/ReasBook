/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_8_4_Mixture

/-!
# Statistical distance and the success probability of a probabilistic bit (Exercise 9.2.3)

The source's conclusion is the `{0,1}`-test bound for the pushed-forward laws of two probabilistic
algorithms wrapped by a probabilistic algorithm `B` that always outputs a bit. At a fixed input `x`
the outputs `Y_i` of `A_i` have laws `q_i : PMF S`, and the output of `B` on a value `s` has law
`B_law s : PMF Bool`; the wrapped algorithms `A'_i` therefore output the bit `1` with probability
`(B_law s) true |> ENNReal.toReal` on a value `s`, so `Y'_i` has law `q_i.bind B_law` on
`Bool`, whose point mass at `true` is the binary event `Y'_i = 1`. The finite-image hypothesis
on `Y_i` is encoded by `[Fintype S]`.
-/

open MeasureTheory ProbabilityTheory

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {S : Type u}

/-- Exercise 9.2.3: let `A₁` and `A₂` be probabilistic algorithms and let `B` be any probabilistic
algorithm that always outputs `0` or `1`; let `A'ᵢ` be the algorithm that on input `x` outputs
`B(Aᵢ(x))`. Fix an input `x`, let `Yᵢ` be the output of `Aᵢ` on `x` with law `qᵢ : PMF S`, and let
`B_law : S → PMF Bool` be the law of `B` on a drawn value. Then the wrapped output `Y'ᵢ = B(Aᵢ(x))`
has law `qᵢ.bind B_law : PMF Bool`, and `P[Y'ᵢ = 1] = (qᵢ.bind B_law).phiMass (fun b ↦ b = true)`.
Assuming the images of `Y₁` and `Y₂` are finite, encoded by `[Fintype S]`, the conclusion is
`|P[Y'₁ = 1] - P[Y'₂ = 1]| ≤ Δ[Y₁; Y₂]`, i.e.
`|(q₁.bind B_law).phiMass (fun b ↦ b = true) - (q₂.bind B_law).phiMass (fun b ↦ b = true)|
  ≤ q₁.statisticalDistance q₂`. -/
theorem phiMass_bind_sub_le_statisticalDistance [Fintype S]
    (q₁ q₂ : PMF S) (B_law : S → PMF Bool) :
    |(q₁.bind B_law).phiMass (fun b : Bool ↦ b = true) -
        (q₂.bind B_law).phiMass (fun b : Bool ↦ b = true)| ≤
      q₁.statisticalDistance q₂ :=
  sorry

end PMF

end ProbabilityTheory
