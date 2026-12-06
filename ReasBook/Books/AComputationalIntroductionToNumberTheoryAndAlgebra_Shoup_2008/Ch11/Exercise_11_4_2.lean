/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import Mathlib.Data.Nat.ModEq
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The local prime-power logarithms are x modulo the full prime powers, with bases of those exact orders. -/
theorem pohlig_hellman_local_logs (p : ℕ) [Fact p.Prime]
    (f : List (ℕ × ℕ)) (hf : sourcePrimeFactorization p f)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = p - 1)
    (x : ℕ) (hx : x < p - 1) (hα : γ ^ x = α) :
    ∀ a ∈ f,
      let qPower := a.1 ^ a.2
      let base := γ ^ ((p - 1) / qPower)
      let target := α ^ ((p - 1) / qPower)
      orderOf base = qPower ∧ x % qPower < qPower ∧
      base ^ (x % qPower) = target ∧ Nat.ModEq qPower x (x % qPower) := by sorry

end AntStatements.Ch11
