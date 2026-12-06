/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.Real.Sqrt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt

/-!
# Power bases `1, √2` of `ℚ[√2]` and `1, ∛2, ∛4` of `ℚ[∛2]`

The concrete `ℚ`-power bases of the adjoined fields from Example 16.9.3 (source Example 16.17),
with their dimensions `2` and `3`.
-/

@[expose] public section

namespace Ch16

/-- The power basis `1, √2` of `ℚ[√2]` over `ℚ`. -/
noncomputable abbrev sqrtTwoPowerBasis : PowerBasis ℚ (Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) :=
  Algebra.adjoin.powerBasis' (Exercise_16_10_3.isIntegral_sqrt_two)

/-- The power basis `1, ∛2, ∛4` of `ℚ[∛2]` over `ℚ`. -/
noncomputable abbrev cbrtTwoPowerBasis :
    PowerBasis ℚ (Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) :=
  Algebra.adjoin.powerBasis' (Exercise_16_10_3.isIntegral_realCbrt_two)

/-- `sqrtTwoPowerBasis` has dimension `2 = deg (X ^ 2 - 2)`. -/
theorem sqrtTwoPowerBasis_dim : sqrtTwoPowerBasis.dim = 2 := sorry

/-- `cbrtTwoPowerBasis` has dimension `3 = deg (X ^ 3 - 2)`. -/
theorem cbrtTwoPowerBasis_dim : cbrtTwoPowerBasis.dim = 3 := sorry

/-- `sqrtTwoPowerBasis` generates `√2` as `gen`. -/
theorem sqrtTwoPowerBasis_gen : sqrtTwoPowerBasis.gen = Real.sqrt 2 := sorry

/-- `cbrtTwoPowerBasis` generates `∛2` as `gen`. -/
theorem cbrtTwoPowerBasis_gen : cbrtTwoPowerBasis.gen = Exercise_16_10_3.realCbrt 2 := sorry

end Ch16
