/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.SourceFloydDiscreteLog
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
namespace AntStatements.Ch11
attribute [local instance] Classical.propDecidable

/-- The explicitly assumed random function is a query oracle on encoded group elements.
Only key0 returns a value; request/response bits are charged by RandomIntRAM. -/
def sourceFloydFunctionOracle {p q : ℕ} [NeZero p] [NeZero q]
    (γ : (ZMod p)ˣ) (F : Subgroup.zpowers γ → ZMod q) : ANTLocal.RandomIntRAM.Oracles :=
  fun key request => if key = 0 then
    if h : ∃ β : Subgroup.zpowers γ,
        request = ANTLocal.IntRAM.serialize [(((β.val : (ZMod p)ˣ) : ZMod p).val : ℤ)] then
      ANTLocal.IntRAM.serialize [((F (Classical.choose h)).val : ℤ)]
    else [] else []

/-- The source averages over all equally likely functions F; it does not assert a square-root bound for every F.
This is an explicit random-function oracle model, and the oracle's internal implementation is not counted. -/
theorem floyd_random_function_time_and_failure :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, ∃ c : ℝ,
      0 < C ∧ 0 < K ∧ 0 < c ∧
      ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ),
      orderOf γ = q → α ∈ Subgroup.zpowers γ →
      let input := [(p : ℤ),(q : ℤ),((γ : ZMod p).val : ℤ),((α : ZMod p).val : ℤ)]
      let law := PMF.uniformOfFintype (Subgroup.zpowers γ → ZMod q)
      (∀ F : Subgroup.zpowers γ → ZMod q,
        ANTLocal.RandomIntRAM.outcomeProbability program (sourceFloydFunctionOracle γ F) input
          (fun out => out = [-1] ∨ ∃ x : ℕ, x < q ∧ γ ^ x = α ∧ out = [(x : ℤ)]) = 1 ∧
        ANTLocal.RandomIntRAM.StoreBound program (sourceFloydFunctionOracle γ F) input C d) ∧
      (∑ F : Subgroup.zpowers γ → ZMod q,
        law F * ANTLocal.RandomIntRAM.expectedTime program (sourceFloydFunctionOracle γ F) input) ≤
          ENNReal.ofReal (K * Real.sqrt q * (q.size + 1) * (p.size + 1)^2) ∧
      (∑ F : Subgroup.zpowers γ → ZMod q,
        law F * ANTLocal.RandomIntRAM.outcomeProbability program (sourceFloydFunctionOracle γ F)
          input (fun out => out = [-1])) ≤ ENNReal.ofReal (K * Real.exp (-c * q)) := by sorry
end AntStatements.Ch11
