/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_7_10
@[expose] public section
open scoped BigOperators
namespace AntStatements.Ch8
/-- The key set uses ell field elements instead of ell+1. -/
theorem reduced_key_set_is_smaller (p ℓ : ℕ) [Fact p.Prime] :
    Fintype.card (Fin ℓ → ZMod p) < Fintype.card (ZMod p × (Fin ℓ → ZMod p)) := by sorry
/-- A universally hashing reduced-key family is not pairwise independent. -/
theorem reducedKeyVectorHash_not_pairwiseIndependent (p ℓ : ℕ) [Fact p.Prime] :
    ¬ HashFamily.IsPairwiseIndependent (reducedKeyVectorHash (p := p) (ℓ := ℓ)) := by sorry
end AntStatements.Ch8
