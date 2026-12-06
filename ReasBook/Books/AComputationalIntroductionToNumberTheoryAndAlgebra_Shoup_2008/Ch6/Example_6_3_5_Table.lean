/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_2_FiveCosets

/-!
# The addition table of `Z_6 / 3G`

Shoup, Example 6.30 and 6.32 (labelled Example 6.3.5 here): adding cosets of `H = 3G` in
`G = ZMod 6`. Read off from the full addition table of `Z_6` (grouping elements by coset), and
confirmed by additivity of the renaming `Z_6 / 3G ≃+ Z_3`, the quotient table is `α + α = α`,
`α + β = β + α = β`, `α + γ = γ + α = γ`, `β + β = γ`, `β + γ = γ + β = α`, `γ + γ = β`.
This module records the nine entries and representative-independence of coset sums.
-/

public section

namespace Ch6

/-- The entry `α + α = α` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixZero_cosetSixZero :
    cosetSixZero + cosetSixZero = cosetSixZero :=
  sorry

/-- The entry `α + β = β` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixZero_cosetSixOne :
    cosetSixZero + cosetSixOne = cosetSixOne :=
  sorry

/-- The entry `α + γ = γ` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixZero_cosetSixTwo :
    cosetSixZero + cosetSixTwo = cosetSixTwo :=
  sorry

/-- The entry `β + α = β` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixOne_cosetSixZero :
    cosetSixOne + cosetSixZero = cosetSixOne :=
  sorry

/-- The entry `β + β = γ` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixOne_cosetSixOne :
    cosetSixOne + cosetSixOne = cosetSixTwo :=
  sorry

/-- The entry `β + γ = α` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixOne_cosetSixTwo :
    cosetSixOne + cosetSixTwo = cosetSixZero :=
  sorry

/-- The entry `γ + α = γ` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixTwo_cosetSixZero :
    cosetSixTwo + cosetSixZero = cosetSixTwo :=
  sorry

/-- The entry `γ + β = α` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixTwo_cosetSixOne :
    cosetSixTwo + cosetSixOne = cosetSixZero :=
  sorry

/-- The entry `γ + γ = β` of the addition table of `G / H`. -/
theorem quotientSixModThree_add_cosetSixTwo_cosetSixTwo :
    cosetSixTwo + cosetSixTwo = cosetSixOne :=
  sorry

/-- The sum of two cosets of `H` in `G` is independent of the chosen representatives. -/
theorem quotientSixModThree_add_wellDefined {a a' b b' : ZMod 6}
    (ha : cosetSix a = cosetSix a') (hb : cosetSix b = cosetSix b') :
    cosetSix (a + b) = cosetSix (a' + b') :=
  sorry

end Ch6

end
