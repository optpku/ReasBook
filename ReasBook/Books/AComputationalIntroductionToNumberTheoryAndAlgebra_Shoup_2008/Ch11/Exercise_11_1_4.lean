/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDLProgramContracts
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- Inline the actual efficient order program to obtain a genuine efficient randomized complete factorization program. -/
theorem factoring_from_order_actual_program (orderProgram : ANTLocal.IntRAM.Program)
    (horder : SourceOrderPolynomialTime orderProgram) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ n : ℕ, 0 < n →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ)]
        (fun out => ∃ fs : List ℕ, out = fs.map Int.ofNat ∧ fs.prod = n ∧ ∀ p ∈ fs, p.Prime)
        (K * (n.size + 1)^e : ℝ≥0∞) C d := by sorry

end AntStatements.Ch11
