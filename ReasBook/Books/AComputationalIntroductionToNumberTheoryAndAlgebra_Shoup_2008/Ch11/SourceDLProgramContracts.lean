/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The supplied efficient order algorithm must be a real finite deterministic program. -/
def SourceOrderPolynomialTime (orderProgram : ANTLocal.IntRAM.Program) : Prop :=
  ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧ ∀ (n : ℕ) (hn : 0 < n),
    letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
    ∀ a : (ZMod n)ˣ, ANTLocal.IntRAM.ComputesWithin orderProgram
      [(n : ℤ),((a : ZMod n).val : ℤ)] [(orderOf a : ℤ)] (K * (n.size + 1)^e) C d

/-- The source average-case distinguisher is an actual finite random program with a uniform polynomial bound. -/
def SourceDDHPolynomialTime (program : ANTLocal.RandomIntRAM.Program) : Prop :=
  ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
    ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (γ : (ZMod p)ˣ), orderOf γ = q →
    ∀ Γ, Γ ∈ sourceRandomTripleSet p q γ →
    ANTLocal.RandomIntRAM.ExpectedWithin program (sourceDDHInput p q γ Γ)
      (fun out => out = [0] ∨ out = [1]) (K * (p.size + 1)^e : ℝ≥0∞) C d

end AntStatements.Ch11
