/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The short-exponent algorithm uses only the supplied small primes, not a full factorization. -/
theorem short_exponent_actual_program :
    ∃ program : ANTLocal.IntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p : ℕ) [Fact p.Prime] (y xHat : ℕ), 0 < y →
      ∀ (qs : List ℕ), qs.Nodup → qs.toFinset = sourceSmallPrimes p y →
      ∀ (γ α : (ZMod p)ˣ), orderOf γ = p - 1 →
      ∀ x : ℕ, x < p - 1 → γ ^ x = α → x < xHat →
      ANTLocal.IntRAM.ComputesWithin program
        ([(p : ℤ),(y : ℤ),(xHat : ℤ),((γ : ZMod p).val : ℤ),((α : ZMod p).val : ℤ)] ++
          qs.map Int.ofNat)
        [(x : ℤ)]
        (K * (Real.sqrt y + Real.sqrt ((xHat : ℝ) / sourceSmallPrimePowerPart p y)) *
          (p.size + 1)^e) C d := by sorry

end AntStatements.Ch11
