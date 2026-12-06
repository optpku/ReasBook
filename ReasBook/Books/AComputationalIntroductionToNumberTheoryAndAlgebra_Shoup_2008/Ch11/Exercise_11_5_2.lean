/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceDiscreteLog
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceFloydDiscreteLog
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- Only actual states reached from initialization are used; an arbitrary guard state is insufficient. -/
theorem floyd_successful_output_is_discrete_log {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (F : (ZMod p)ˣ → ZMod q) (n : ℕ)
    (hcollision : (sourceFloydStateAt γ α F n).slow = (sourceFloydStateAt γ α F n).fast)
    (hsmall : (sourceFloydStateAt γ α F n).index < q) :
    let a := sourceFloydStateAt γ α F n
    let out := ((a.slowExponent - a.fastExponent) / (a.index : ZMod q)).val
    out < q ∧ γ ^ out = α ∧
      ∀ x : ℕ, x < q → γ ^ x = α → out = x := by sorry

end AntStatements.Ch11
