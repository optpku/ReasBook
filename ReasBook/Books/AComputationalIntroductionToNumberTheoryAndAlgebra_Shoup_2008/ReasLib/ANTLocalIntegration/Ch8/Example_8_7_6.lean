/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8


/-- Encoding short bit blocks as integers gives injective input encoding when2^k≤p. -/
def bitBlockEncoding (p k ℓ : ℕ) (bits : Fin ℓ → Fin k → Bool) : Fin ℓ → ZMod p :=
  fun i => ((∑ j : Fin k, if bits i j then 2 ^ (j : ℕ) else 0 : ℕ) : ZMod p)

theorem bitBlockEncoding_injective (p k ℓ : ℕ) [Fact p.Prime] (hpk : 2 ^ k ≤ p) :
    Function.Injective (bitBlockEncoding p k ℓ) := by sorry

/-- Bertrand's postulate allows an output prime within a factor of two of a desired size. -/
theorem output_prime_within_factor_two (m : ℕ) (hm : 0 < m) :
    ∃ p : ℕ, p.Prime ∧ m ≤ p ∧ p ≤ 2 * m := by sorry

end AntStatements.Ch8
