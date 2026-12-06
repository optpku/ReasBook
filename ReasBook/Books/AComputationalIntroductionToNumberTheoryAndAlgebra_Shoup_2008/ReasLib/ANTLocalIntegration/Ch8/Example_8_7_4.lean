/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
noncomputable section
open scoped BigOperators
namespace AntStatements.Ch8
/-- The affine vector family following the source passage compresses long inputs to one field value. -/
def sourceLongInputHash (p ℓ : ℕ) (r : Fin (ℓ + 1) → ZMod p) (s : Fin ℓ → ZMod p) : ZMod p :=
  r 0 + ∑ i, r i.succ * s i

/-- Exact uniform one- and two-input laws express the promised long-to-short pairwise independence. -/
theorem long_input_pairwise_hash (p ℓ : ℕ) [Fact p.Prime] (hℓ : 0 < ℓ) :
    Fintype.card (Fin ℓ → ZMod p) = p ^ ℓ ∧
    (∀ s, (PMF.uniformOfFintype (Fin (ℓ + 1) → ZMod p)).map
      (fun r => sourceLongInputHash p ℓ r s) = PMF.uniformOfFintype (ZMod p)) ∧
    (∀ s t, s ≠ t → (PMF.uniformOfFintype (Fin (ℓ + 1) → ZMod p)).map
      (fun r => (sourceLongInputHash p ℓ r s, sourceLongInputHash p ℓ r t)) =
        PMF.uniformOfFintype (ZMod p × ZMod p)) := by sorry
end AntStatements.Ch8
