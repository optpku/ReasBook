/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_2_FiveCosets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

open scoped Pointwise

/-!
# Example 6.3.2: the three cosets of `3G` in `Z_6`

Shoup, Example 6.30 (labelled Example 6.3.2 here), section 6.3. With `G = Z_6` the additive group
of residue classes `[0], …, [5]` modulo `6` and `H = 3G = {[0], [3]}`, the cosets of `H` are
`{[0], [3]}`, `[1] + H = {[1], [4]}`, and `[2] + H = {[2], [5]}`. These are the only cosets of
`H` in `G`, they partition `Z_6`, and each contains two elements, each itself a residue class
modulo `6`.

The concrete quotient `Ch6.quotientSixModThree`, the class map `Ch6.cosetSix`, the three coset
classes and the additive coset bridges live in the flat sibling modules
`Ch6.Example_6_3_2_FiveCosets`. The labelled entries below
are atomic bridges to those owners.
-/

public section

namespace Ch6

/-- `Example 6.3.2 (1)`: the coset of `H` containing the residue class `[1]` is
`[1] + H = {[1], [4]}`. -/
theorem example_6_3_2_coset_one :
    (1 : ZMod 6) +ᵥ (threeMulZModSix : Set (ZMod 6)) = {(1 : ZMod 6), 4} :=
  cosetSixOne_addCoset

/-- `Example 6.3.2 (2)`: the coset of `H` containing the residue class `[2]` is
`[2] + H = {[2], [5]}`. -/
theorem example_6_3_2_coset_two :
    (2 : ZMod 6) +ᵥ (threeMulZModSix : Set (ZMod 6)) = {(2 : ZMod 6), 5} :=
  cosetSixTwo_addCoset

/-- `Example 6.3.2 (3)`: the cosets `{[0], [3]}`, `{[1], [4]}`, and `{[2], [5]}` are the only
cosets of `H` in `G`. -/
theorem example_6_3_2_only_cosets (q : quotientSixModThree) :
    q = cosetSixZero ∨ q = cosetSixOne ∨ q = cosetSixTwo :=
  eq_cosetSix_zero_or_one_or_two q

/-- `Example 6.3.2 (4)`: the three cosets of `H` form a partition of `Z_6`. -/
theorem example_6_3_2_partition :
    Setoid.IsPartition ({S : Set (ZMod 6) | ∃ a : ZMod 6, S = {x | cosetSix x = cosetSix a}}) :=
  cosetSix_partition

/-- `Example 6.3.2 (5)`: each coset of `H` in `G` contains two elements. -/
theorem example_6_3_2_card_cosets :
    Nat.card {x : ZMod 6 | cosetSix x = cosetSixZero} = 2 ∧
      Nat.card {x : ZMod 6 | cosetSix x = cosetSixOne} = 2 ∧
      Nat.card {x : ZMod 6 | cosetSix x = cosetSixTwo} = 2 :=
  ⟨card_cosetSixZero, card_cosetSixOne, card_cosetSixTwo⟩

/-- `Example 6.3.2 (6)`: each element of each coset is itself a coset of `6ℤ` in `ℤ`, i.e. a
residue class modulo `6`. -/
theorem example_6_3_2_residue_classes (k n : ℤ) :
    (k : ZMod 6) = (n : ZMod 6) ↔ (6 : ℤ) ∣ k - n :=
  zmodSix_intCast_eq_iff_dvd_sub k n

end Ch6

end

-- Example 6.3.2: canonical owners reused by the example — additive cosets in an abelian group
-- (mathlib quotient classes and `Ch6` additive cosets), and the cosets of the concrete subgroup
-- `3G = zmultiples 3` in `Z_6` with their residue classes modulo `6`.
#check @QuotientAddGroup.eq_iff_sub_mem
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.mem_leftAddCoset_iff
#check @Ch6.leftAddCoset_eq_image
#check @Setoid.IsPartition
#check @Int.quotientZMultiplesNatEquivZMod
#check @Ch6.threeMulZModSix
#check @Ch6.quotientSixModThree
#check @Ch6.cosetSix
#check @Ch6.eq_cosetSix_zero_or_one_or_two
#check @Ch6.cosetSix_partition
#check @Ch6.zmodSix_intCast_eq_iff_dvd_sub
