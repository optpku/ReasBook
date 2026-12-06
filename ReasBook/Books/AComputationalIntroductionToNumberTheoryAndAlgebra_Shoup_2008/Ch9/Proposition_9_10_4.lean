/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourcePrimalityRuntime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomPrime
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The actual first RFN iteration includes all RS, primality, cutoff-product and uniform-threshold work. -/
theorem rfn_first_iteration_actual_time (tester : ANTLocal.IntRAM.Program) (τ : ℕ → ℝ)
    (htester : SourceDeterministicPrimalityTime tester τ) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m),
      ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)]
        (fun out => out = [0] ∨ ∃ fs : List ℕ, out = 1 :: fs.map Int.ofNat ∧ sourceFactoredResult m (fs.map Int.ofNat))
        (ENNReal.ofReal (K * m.size * τ m.size)) C d ∧
      (∀ fs : List ℕ, ANTLocal.RandomIntRAM.outcomeProbability program
        ANTLocal.RandomIntRAM.noOracles [(m : ℤ)] (fun out => out = 1 :: fs.map Int.ofNat) =
          (sourceRFNTrialLaw m).toMeasure {o | o ∈ sourceRFNAccept m ∧ sourceRFNFactors o.1 = fs}) ∧
      ANTLocal.RandomIntRAM.expectedTime program ANTLocal.RandomIntRAM.noOracles [(m : ℤ)] ≤
        ENNReal.ofReal (K * ((∫ ns, (ns.val.length : ℝ) ∂(sourceRSPathLaw m (by omega)).toMeasure) *
          τ m.size + (m.size : ℝ)^2)) ∧
      (∫ ns, (ns.val.length : ℝ) ∂(sourceRSPathLaw m (by omega)).toMeasure) ≤ Real.log m + 2 := by sorry

end AntStatements.Ch9
