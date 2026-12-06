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

/-- The exact representative-modulus fiber M_alpha in source Example8.38. -/
def sourceModulusFiber (m p : ℕ) [NeZero p] (α : ZMod p) : Finset (ZMod p) :=
  Finset.univ.filter (fun β => (α.val : ZMod m) = (β.val : ZMod m))

/-- No divisibility of p by m is required for the punctured-fiber estimate. -/
theorem source_modulus_fiber_bounds (m p : ℕ) [NeZero m] [Fact p.Prime] (α : ZMod p) :
    α ∈ sourceModulusFiber m p α ∧
    ((sourceModulusFiber m p α).card : ℝ) ≤ ⌈(p : ℝ) / m⌉ ∧
    (((sourceModulusFiber m p α).erase α).card : ℝ) ≤
      (⌈(p : ℝ) / m⌉ : ℝ) - 1 ∧
    (⌈(p : ℝ) / m⌉ : ℝ) - 1 ≤ ((p : ℝ) - 1) / m := by sorry

/-- A uniform nonzero multiplier times a nonzero difference is uniform off alpha. -/
theorem source_nonzero_shift_uniform (p : ℕ) [Fact p.Prime]
    (α d : ZMod p) (hd : d ≠ 0) (β : ZMod p) :
    ((PMF.uniformOfFintype ((ZMod p)ˣ)).map (fun u => α + (u : ZMod p) * d)) β =
      if β = α then 0 else ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by sorry

end AntStatements.Ch8
