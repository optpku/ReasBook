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

/-- The initialized slow/fast source algorithm maintains both orbit and exponent identities at every loop entry. -/
theorem floyd_loop_invariant {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (F : (ZMod p)ˣ → ZMod q) (n : ℕ) :
    let a := sourceFloydStateAt γ α F n
    a.index = n + 1 ∧
    a.slow = (sourceFloydMap γ α F)^[n] α ∧
    a.fast = (sourceFloydMap γ α F)^[2*n+1] α ∧
    a.slow = γ ^ a.slowExponent.val * α ^ a.index ∧
    a.fast = γ ^ a.fastExponent.val * α ^ (2 * a.index) := by sorry

end AntStatements.Ch11
