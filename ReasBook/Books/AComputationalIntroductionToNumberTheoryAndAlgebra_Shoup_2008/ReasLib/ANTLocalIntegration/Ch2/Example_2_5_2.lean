/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.FifteenUnits
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_5_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_5_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_5_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_5_1

/-!
# Example 2.5.2: residue classes in `Z_15`, scalar multiples, powers and sums

The source lists the elements of `Z_15^*` with their inverses, then records conventions for sums
`∑_{i = 1}^{k} αᵢ`, integer scalar multiples `kα := ∑_{i = 1}^{k} α`, products `∏_{i = 1}^{k} αᵢ`,
powers `α^k`, the exponent identities (2.7), and the distributive expansion of a product of
two finite sums.

Translation: the residue class `[a]` is `(a : ZMod 15)`, and `Z_15^*` is the unit group
`(ZMod 15)ˣ`. The explicit unit list of this item is `ZMod.unitResidues`, and its inverse-value row
is `ZMod.unitResiduesInv`, related to pointwise inversion by `ZMod.unitResidues_inv`; the eight-pair
inversion data is owned by
`ZMod.Units.invTableFifteen` (Example 2.5.3). The generic
identities are owned by mathlib and by `Ch2/Definition_2_5_1.lean` /
`Ch2/Definition_2_5_2.lean`; they are only `#check`ed below, not restated.
-/

public section

namespace ZMod

open ZMod.Units

/-- Example 2.5.2 (1): the residue classes `[1], [2], [4], [7], [8], [11], [13], [14]` of the
listed elements `α ∈ Z_15^*`, in the source order. -/
def unitResidues : List (ZMod 15) :=
  [1, 2, 4, 7, 8, 11, 13, 14]

/-- Example 2.5.2 (1): the listed elements of `Z_15^*` as units, in the source order, each realized
as `ZMod.unitOfCoprime a _` with residue class `[a]`. -/
def unitResidueUnits : List (ZMod 15)ˣ :=
  [ZMod.unitOfCoprime 1 (by decide), ZMod.unitOfCoprime 2 (by decide),
   ZMod.unitOfCoprime 4 (by decide), ZMod.unitOfCoprime 7 (by decide),
   ZMod.unitOfCoprime 8 (by decide), ZMod.unitOfCoprime 11 (by decide),
   ZMod.unitOfCoprime 13 (by decide), ZMod.unitOfCoprime 14 (by decide)]

/-- Example 2.5.2 (1): the class values of the listed units are the listed residue classes, i.e.
`unitResidues = unitResidueUnits.map Units.val`, keeping the source order. -/
theorem unitResidues_eq_map_val :
    unitResidues = unitResidueUnits.map (fun u ↦ (u : ZMod 15)) :=
  sorry

/-- Example 2.5.2 (1): the listed elements of `Z_15^*` are eight in number. -/
theorem unitResidues_length : unitResidues.length = 8 :=
  sorry

/-- Example 2.5.2 (1): the listed units of `Z_15^*` are eight in number, i.e. the table lists eight
elements `α` with their inverses. -/
theorem unitResidueUnits_length : unitResidueUnits.length = 8 :=
  sorry

/-- Example 2.5.2 (2): the source's inverse row `α⁻¹` of the table, in the source order,
`[1], [8], [4], [13], [2], [11], [7], [14]`. -/
def unitResiduesInv : List (ZMod 15) :=
  [1, 8, 4, 13, 2, 11, 7, 14]

/-- Example 2.5.2 (2): projecting the listed units to class values and inverting them in the unit
group `Z_15^*` gives the class values `[1], [8], [4], [13], [2], [11], [7], [14]`, i.e.
`unitResiduesInv`. This is the value row only; the per-entry correspondence with the `α` row is
not asserted by this statement. -/
theorem unitResidues_inv :
    (unitResidueUnits.map (fun u ↦ u⁻¹)).map (fun u ↦ (u : ZMod 15)) = unitResiduesInv :=
  sorry

end ZMod

/- Example 2.5.2 (2): the eight-pair inversion data `([1], [1])`, `([2], [8])`, `([4], [4])`,
`([7], [13])`, `([8], [2])`, `([11], [11])`, `([13], [7])`, `([14], [14])` is owned by
`ZMod.Units.invTableFifteen` in Example 2.5.3; this item only lists the two rows above. -/
#check @ZMod.Units.invTableFifteen

/- Example 2.5.2 (3): the source's conventions for sums and integer scalar multiples —
the empty sum `∑_{i = 1}^{k} αᵢ` is `[0]` when `k = 0`, `-∑ αᵢ = ∑ (-αᵢ)`, `kα = ∑_{i = 1}^{k} α`,
`k(-α) = (-k)α`, `k[a] = [ka] = [k][a]`, and the identities
`k(ℓα) = (kℓ)α = ℓ(kα)`, `(k+ℓ)α = kα + ℓα`, `k(α + β) = kα + kβ`, `(kα)β = k(αβ) = α(kβ)`,
with `kα` the canonical `ℤ`-scalar action `k • α` — are owned by `Ch2/Definition_2_5_1.lean`. -/
#check @ZMod.zsmul_eq_range_sum
#check @ZMod.zero_zsmul_eq_zero
#check @ZMod.zsmul_neg_eq_neg_zsmul
#check @ZMod.neg_one_zsmul_eq_neg
#check @ZMod.zsmul_intCast_eq_cast_mul
#check @ZMod.zsmul_intCast_eq_intCast_mul
#check @ZMod.zsmul_zsmul_eq_mul
#check @ZMod.zsmul_zsmul_eq_comm
#check @ZMod.add_zsmul_eq_sum
#check @ZMod.zsmul_add_eq_sum
#check @ZMod.zsmul_mul_eq_self
#check @ZMod.zsmul_mul_eq_mul_zsmul

/- Example 2.5.2 (4): the source's product and exponent conventions — the empty product is `[1]`,
the product of elements of `Z_n^*` is a unit with `(∏ αᵢ)⁻¹ = ∏ αᵢ⁻¹`, and `α^k` is defined for all
integers `k` when `α ∈ Z_n^*` — and the exponent identities (2.7),
`(α^ℓ)^k = α^(kℓ) = (α^k)^ℓ`, `α^(k+ℓ) = α^k α^ℓ`, `(αβ)^k = α^k β^k` for non-negative `k, ℓ`
(all `k, ℓ ∈ ℤ` for units), are owned by `Ch2/Definition_2_5_2.lean` and mathlib. -/
#check @ZMod.prod_empty_eq_one
#check @ZMod.prod_isUnit
#check @ZMod.prod_inv_units
#check @ZMod.zpow_inv_eq_zpow_neg
#check @ZMod.pow_eq_prod_replicate
#check @ZMod.pow_zero_residue
#check @pow_mul
#check @mul_pow
#check @pow_add
#check @zpow_add₀
#check @zpow_mul
#check @mul_zpow
#check @ZMod.isUnit_iff_coprime
#check @ZMod.unitsEquivCoprime

/- Example 2.5.2 (5): the source's distributive expansion of a product of two finite sums,
`(α₁ + ⋯ + α_k)(β₁ + ⋯ + β_ℓ) = ∑_{1 ≤ i ≤ k, 1 ≤ j ≤ ℓ} αᵢβⱼ`, is the mathlib identity
`Finset.sum_mul_sum`. -/
#check @Finset.sum_mul_sum
#check @Finset.sum_mul
#check @Finset.mem_range
#check @Finset.sum_range_zero
#check @Finset.sum_neg_distrib
#check @Finset.prod_range_zero

/- Example 2.5.2 (6): the source's final convention of writing `[a]` as `a` is the existing
cast-into-`ZMod n` dictionary, so `(α + 1)(α - 1) = α^2 - 1` is stated without extra notation. -/
#check @ZMod.natCast_self
#check @sub_mul
#check @add_mul
#check @pow_two

end
