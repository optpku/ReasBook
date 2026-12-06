/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# `Remark 8.6.1`: the collision lower bound under mutual independence

The source passes from pairwise independence (Theorem 8.26, formalized as `BallsAndBins.Setup
.collisionProbability_le_card` in `Theorem 8.6.2`) to *mutual* independence of the family
`{X i}_{i ∈ I}`, and observes that the collision bound of Theorem 8.26 still holds, while the
stronger assumption yields a lower bound `P [𝒞] ≥ 1 - exp (-(n (n - 1)) / (2 m))`, where
`n = |I|` and `m = |S|`.

The experiment data, the collision event `𝒞`, and the collision/injectivity bridge are owned by
`BallsAndBins.Setup`; mutual independence is mathlib's `ProbabilityTheory.iIndepFun`. The remark's
two clauses are stated as two atomic theorems in the `Setup` namespace: the lower bound, and the
corollary that the Theorem 8.6.2 upper bound persists under the stronger hypothesis.
-/

open MeasureTheory ProbabilityTheory

public section

universe u

namespace BallsAndBins

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Remark 8.6.1: in the balls-and-bins experiment `B : Setup Ω` with `n = |I|` balls and
`m = |S| > 0` bins, if each coordinate `X i` is measurable and uniformly distributed over `S` and
the family `{X i}_{i ∈ I}` is mutually independent, then the collision probability satisfies
`P [𝒞] ≥ 1 - Real.exp (-(n (n - 1)) / (2 m))`, i.e.
`B.P.real B.collision ≥ 1 - Real.exp (-((card I * (card I - 1) : ℝ)) / (2 * card S))`. -/
theorem collisionProbability_ge_one_sub_exp (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hIndep : iIndepFun B.X B.P)
    [MeasurableSingletonClass B.S] [Nonempty B.S] :
    B.P.real B.collision ≥
      1 - Real.exp (-(((Fintype.card B.I : ℝ) * ((Fintype.card B.I : ℝ) - 1)) /
        (2 * (Fintype.card B.S : ℝ)))) := sorry

/-- The remark's note that Theorem 8.26 remains valid under the stronger hypothesis of mutual
independence: since `iIndepFun` entails pairwise independence, the collision probability is at most
`n (n - 1)/(2m)`, i.e. the Theorem 8.6.2 estimate follows from `iIndepFun B.X B.P`. -/
theorem collisionProbability_le_card_of_iIndepFun (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hIndep : iIndepFun B.X B.P)
    [MeasurableSingletonClass B.S] [Nonempty B.S] :
    B.P B.collision ≤
      ((Fintype.card B.I * (Fintype.card B.I - 1) : ℕ) : ENNReal) *
        (2 * Fintype.card B.S : ENNReal)⁻¹ := sorry

end Setup

end BallsAndBins
end
