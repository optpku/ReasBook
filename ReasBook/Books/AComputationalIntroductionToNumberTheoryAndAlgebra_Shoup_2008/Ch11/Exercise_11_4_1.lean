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

/-- The supplied full-group discrete logarithm and factorization data have their exact source meaning. -/
structure SourcePohligHellmanInput where
  p : ℕ
  prime : p.Prime
  factors : List (ℕ × ℕ)
  factorization : sourcePrimeFactorization p factors
  generator : (ZMod p)ˣ
  generator_order : orderOf generator = p - 1
  target : (ZMod p)ˣ

theorem pohlig_hellman_input_unique_log (I : SourcePohligHellmanInput) :
    ∃! x : Fin (I.p - 1), I.generator ^ x.val = I.target := by sorry

end AntStatements.Ch11
