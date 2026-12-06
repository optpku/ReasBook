/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling
public import Mathlib.Data.Nat.Log
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- RN' reads a fixed ceil(log2m)+k-bit word and reduces its integer encoding modulo m. -/
def sourceRNPrime (m k : ℕ) [NeZero m] : Fin (2 ^ (sourceRNWidth m + k)) → Fin m :=
  fun bits => Fin.ofNat m bits.val

/-- The total finite-input algorithm has no rejection loop and its output distance is at most2^-k. -/
theorem rn_prime_statistical_accuracy (m k : ℕ) [NeZero m] :
    ((PMF.uniformOfFintype (Fin (2 ^ (sourceRNWidth m + k)))).map (sourceRNPrime m k)).statisticalDistance
      (PMF.uniformOfFintype (Fin m)) ≤ ((2 : ℝ) ^ k)⁻¹ := by sorry


/-- The finite RN' program terminates on every bit choice after O(ell+k)
actual instructions and has exactly the modular uniform-word output law. -/
theorem rn_prime_actual_strict_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ K : ℕ, 0 < K ∧
      ANTLocal.RandomIntRAM.NoOracle program ∧
      ∀ m k : ℕ, 0 < m → 0 < k →
      (∀ s, s ∈ (ANTLocal.RandomIntRAM.run program ANTLocal.RandomIntRAM.noOracles
          [(m : ℤ),(k : ℤ)] (K * (m.size+k))).support → s.status = .done) ∧
      (∀ y : ℕ, ANTLocal.RandomIntRAM.outcomeProbability program
          ANTLocal.RandomIntRAM.noOracles [(m : ℤ),(k : ℤ)]
          (fun out => out = [(y : ℤ)]) =
        (((PMF.uniformOfFintype (Fin (2 ^ (sourceRNWidth m + k)))).map
          (fun w => w.val % m)) y)) := by sorry

theorem rn_prime_nonuniform_when_not_power_two (m k : ℕ) [NeZero m]
    (hm : ¬ ∃ ell : ℕ, m = 2 ^ ell) :
    ((PMF.uniformOfFintype (Fin (2 ^ (sourceRNWidth m + k)))).map (sourceRNPrime m k)) ≠
      PMF.uniformOfFintype (Fin m) := by sorry

end AntStatements.Ch9
