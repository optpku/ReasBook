/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8


/-- An injective encoding into the single-field input set forces the prime at least as large as the input set. -/
theorem single_field_encoding_requires_large_prime {S : Type*} [Fintype S]
    (p : ℕ) [Fact p.Prime] (encode : S → ZMod p) (hinj : Function.Injective encode) :
    Fintype.card S ≤ p := by sorry

/-- Vector inputs have p^ell possible values while the output field still has p elements. -/
theorem vector_hash_input_output_sizes (p ℓ : ℕ) [Fact p.Prime] (hℓ : 1 < ℓ) :
    Fintype.card (Fin ℓ → ZMod p) = p ^ ℓ ∧
      Fintype.card (ZMod p) < Fintype.card (Fin ℓ → ZMod p) := by sorry

end AntStatements.Ch8

/-!
Vector inputs let a hash construction cover a larger input set while using arithmetic in the same finite output field. See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 275.





-/

/-! See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 275.

-/
