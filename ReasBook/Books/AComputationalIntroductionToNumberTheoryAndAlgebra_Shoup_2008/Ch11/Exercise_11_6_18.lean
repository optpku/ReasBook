/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDDHRerandomization
public import Mathlib.Data.Nat.ModEq
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The actual scalar experiment is uniform on DH triples for a DH input and on all triples otherwise. -/
theorem ddh_randomization_exact_law {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ : (ZMod p)ˣ) (hγ : orderOf γ = q)
    (Γ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) (hΓ : Γ ∈ sourceRandomTripleSet p q γ) :
    sourceDDHRandomizedLaw (q := q) γ Γ = if Γ ∈ sourceDDHSet p q γ then
      PMF.uniformOfFinset (sourceDDHSet p q γ) (by sorry) else
      PMF.uniformOfFinset (sourceRandomTripleSet p q γ) (by sorry) := by sorry

/-- The rerandomization has a genuine fair-bit RAM implementation with expected polynomial time. -/
theorem ddh_rerandomization_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K e : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (γ : (ZMod p)ˣ), orderOf γ = q →
      ∀ Γ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ, Γ ∈ sourceRandomTripleSet p q γ →
      ANTLocal.RandomIntRAM.ExpectedWithin program (sourceDDHInput p q γ Γ)
        (fun out => ∃ Δ ∈ sourceRandomTripleSet p q γ, out = sourceTripleEncoding Δ)
        (K * (p.size + 1)^e : ℝ≥0∞) C d ∧
      ∀ Δ : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
        ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
          (sourceDDHInput p q γ Γ) (fun out => out = sourceTripleEncoding Δ) =
          sourceDDHRandomizedLaw (q := q) γ Γ Δ := by sorry

end AntStatements.Ch11
