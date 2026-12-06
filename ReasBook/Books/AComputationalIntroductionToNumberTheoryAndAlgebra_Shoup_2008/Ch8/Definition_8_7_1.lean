/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Algebra.Field.ZMod
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceAffineHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- Source Example8.38 proof: affine field values are uniform and independent of the nonzero multiplier. -/
theorem affine_reduction_collision_decomposition (m p : ℕ) [NeZero m] [Fact p.Prime]
    (s t : ZMod p) (hst : s ≠ t) :
    let μ := (PMF.uniformOfFintype (ZMod p × (ZMod p)ˣ)).toMeasure
    let Y := fun r : ZMod p × (ZMod p)ˣ => r.1 + (r.2 : ZMod p) * s
    (IndepFun Y Prod.snd μ) ∧
    (∀ α, μ.real {r | Y r = α} = 1 / p) ∧
    μ.real {r | sourceAffineReduced m p r s = sourceAffineReduced m p r t} =
      ∑ α : ZMod p,
        μ.real {r | (α.val : ZMod m) = ((α + (r.2 : ZMod p) * (t - s)).val : ZMod m)} *
          μ.real {r | Y r = α} ∧
    (∀ α : ZMod p,
      μ.real {r | (α.val : ZMod m) = ((α + (r.2 : ZMod p) * (t - s)).val : ZMod m)} ≤ 1 / m) ∧
    μ.real {r | sourceAffineReduced m p r s = sourceAffineReduced m p r t} ≤ 1 / m := by sorry

end AntStatements.Ch8
