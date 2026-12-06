/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Complement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_18_SignDecomposition

/-!
# Example 6.4.18 (Shoup, Example 6.52)

The multiplicative group `ℚˣ` of nonzero rationals is the internal direct product of the sign
subgroup `H₁ = {±1}` and the subgroup `H₂` of positive rationals: `ℚˣ = H₁ · H₂`,
`H₁ ∩ H₂ = {1}`, hence by Theorem 6.4.7 there is a group isomorphism
`ℚˣ ≃* H₁ × H₂`.

The concrete subgroups, their membership characterizations, the sign/positive part maps, the
subgroup-lattice equalities, the elementwise factorization, and the bundled equivalence
`unitsEquivSignProdPos` live in the imported module
`Ch6.Example_6_4_18_SignDecomposition`; this file states the source clauses.
-/

public section

namespace Ch6.Rat

/-- Example 6.4.18 (1): `Qˣ = H₁ · H₂`, i.e. `ℚˣ` is spanned by the sign subgroup
`H₁ = {±1}` and the positive-rational subgroup `H₂`. -/
theorem signSubgroup_sup_posSubgroup_eq_top : signSubgroup ⊔ posSubgroup = ⊤ :=
  sorry

/-- Example 6.4.18 (2): `H₁ ∩ H₂ = {1}`, i.e. the sign subgroup and the positive-rational
subgroup meet trivially. -/
theorem signSubgroup_inf_posSubgroup_eq_bot : signSubgroup ⊓ posSubgroup = ⊥ :=
  sorry

/-- Example 6.4.18 (3): `H₁` and `H₂` form an internal direct product of `ℚˣ`, so by
Theorem 6.4.7 there is a group isomorphism `ℚˣ ≃* H₁ × H₂` sending `x` to its sign and
positive parts, with inverse `(a, b) ↦ a * b`. -/
noncomputable def unitsEquivSignProdPosSource : ℚˣ ≃* signSubgroup × posSubgroup :=
  unitsEquivSignProdPos

/-- The two source subgroups form an internal direct product in the sense of
`Subgroup.IsComplement'`: every unit is uniquely a sign times a positive rational. -/
theorem signSubgroup_isComplement' : Subgroup.IsComplement' signSubgroup posSubgroup :=
  sorry

end Ch6.Rat

end
