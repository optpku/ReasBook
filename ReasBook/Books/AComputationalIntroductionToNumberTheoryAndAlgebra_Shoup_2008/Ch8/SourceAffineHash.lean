/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- Source representative reduction: perform field arithmetic before reducing its canonical integer representative. -/
def sourceAffineReduced (m p : ℕ) [NeZero p]
    (r : ZMod p × (ZMod p)ˣ) (s : ZMod p) : ZMod m :=
  ((r.1 + (r.2 : ZMod p) * s).val : ZMod m)

def sourceReducedVector (p ℓ : ℕ) (r : Fin ℓ → ZMod p) (s : Fin (ℓ + 1) → ZMod p) : ZMod p :=
  s 0 + ∑ i : Fin ℓ, r i * s i.succ

def sourceDifferenceForm (p ℓ : ℕ) (s t : Fin (ℓ + 1) → ZMod p) :
    (Fin ℓ → ZMod p) →+ ZMod p where
  toFun r := ∑ i : Fin ℓ, r i * (t i.succ - s i.succ)
  map_zero' := by simp
  map_add' := by sorry

end AntStatements.Ch8
