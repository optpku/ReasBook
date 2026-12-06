/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_5_Equiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_5_Table

/-!
# Example 6.3.5: the quotient `Z_6 / 3G` is a renaming of `Z_3`

Shoup, Example 6.32: with `G = ZMod 6` and `H = 3G = {[0], [3]}`, the quotient `G / H` has
order `3`, with cosets `α = {[0], [3]}`, `β = {[1], [4]}`, `γ = {[2], [5]}`. If we write out an
addition table for `G`, grouping together elements in cosets of `H`, then the sum of any element
of one coset and any element of another lies in a fixed coset (Theorem 6.16), so this gives an
addition table for `G / H`. Replacing `α`, `β`, `γ` by the classes of `0`, `1`, `2` modulo `3`
turns that table into the addition table of `Z_3`, so `G / H` is a renaming of `Z_3`.

The coset owners are those of `Ch6.Example_6_3_2_FiveCosets`; the renaming is the bundled
additive equivalence `Ch6.quotientSixModThreeEquivZModThree` of
`Ch6.Example_6_3_5_Equiv`, and the table is recorded in `Ch6.Example_6_3_5_Table`.
-/

public section

namespace Ch6

/-- Example 6.3.5 (1): the subgroup `H = 3G` is `{[0], [3]}`. -/
theorem example_6_3_5_subgroup :
    (threeMulZModSix : Set (ZMod 6)) = {(0 : ZMod 6), 3} :=
  threeMulZModSix_coe

/-- Example 6.3.5 (2): the coset `α` is `{[0], [3]}`. -/
theorem example_6_3_5_coset_zero :
    {x : ZMod 6 | cosetSix x = cosetSixZero} = ({(0 : ZMod 6), 3} : Set (ZMod 6)) :=
  cosetSixZero_set

/-- Example 6.3.5 (3): the coset `β` is `{[1], [4]}`. -/
theorem example_6_3_5_coset_one :
    {x : ZMod 6 | cosetSix x = cosetSixOne} = ({(1 : ZMod 6), 4} : Set (ZMod 6)) :=
  cosetSixOne_set

/-- Example 6.3.5 (4): the coset `γ` is `{[2], [5]}`. -/
theorem example_6_3_5_coset_two :
    {x : ZMod 6 | cosetSix x = cosetSixTwo} = ({(2 : ZMod 6), 5} : Set (ZMod 6)) :=
  cosetSixTwo_set

/-- Example 6.3.5 (5): `α`, `β`, `γ` are pairwise distinct cosets. -/
theorem example_6_3_5_cosets_distinct :
    cosetSixZero ≠ cosetSixOne ∧ cosetSixZero ≠ cosetSixTwo ∧
      cosetSixOne ≠ cosetSixTwo :=
  ⟨cosetSixZero_ne_cosetSixOne, cosetSixZero_ne_cosetSixTwo, cosetSixOne_ne_cosetSixTwo⟩

/-- Example 6.3.5 (6): `G / H` consists of exactly the cosets `α`, `β`, `γ`. -/
theorem example_6_3_5_all_cosets (q : quotientSixModThree) :
    q = cosetSixZero ∨ q = cosetSixOne ∨ q = cosetSixTwo :=
  eq_cosetSix_zero_or_one_or_two q

/-- Example 6.3.5 (7): the quotient group `G / H` has order `3`. -/
theorem example_6_3_5_card : Nat.card quotientSixModThree = 3 :=
  quotientSixModThree_card

/-- Example 6.3.5 (8): the quotient is a renaming of `Z_3`, given by the additive equivalence
sending the coset `[a]_H` to the residue class of `a` modulo `3`. -/
theorem example_6_3_5_renaming (a : ZMod 6) :
    quotientSixModThreeEquivZModThree (cosetSix a) = (ZMod.cast a : ZMod 3) :=
  quotientSixModThreeEquivZModThree_apply a

/-- Example 6.3.5 (9): the renaming sends `α` to the class of `0` modulo `3`. -/
theorem example_6_3_5_image_zero :
    quotientSixModThreeEquivZModThree cosetSixZero = 0 :=
  quotientSixModThreeEquivZModThree_zero

/-- Example 6.3.5 (10): the renaming sends `β` to the class of `1` modulo `3`. -/
theorem example_6_3_5_image_one :
    quotientSixModThreeEquivZModThree cosetSixOne = 1 :=
  quotientSixModThreeEquivZModThree_one

/-- Example 6.3.5 (11): the renaming sends `γ` to the class of `2` modulo `3`. -/
theorem example_6_3_5_image_two :
    quotientSixModThreeEquivZModThree cosetSixTwo = 2 :=
  quotientSixModThreeEquivZModThree_two

/-- Addition in `ZMod 6` with the elements grouped by their three cosets of `3G`. -/
theorem example_6_3_5_grouped_addition_table :
    let rows : List (ZMod 6) := [0, 3, 1, 4, 2, 5]
    rows.map (fun a => rows.map (a + ·)) =
      [[0, 3, 1, 4, 2, 5], [3, 0, 4, 1, 5, 2], [1, 4, 2, 5, 3, 0],
       [4, 1, 5, 2, 0, 3], [2, 5, 3, 0, 4, 1], [5, 2, 0, 3, 1, 4]] :=
  sorry

/-- Example 6.3.5 (12): the table entry `α + α = α`. -/
theorem example_6_3_5_add_alpha_alpha :
    cosetSixZero + cosetSixZero = cosetSixZero :=
  quotientSixModThree_add_cosetSixZero_cosetSixZero

/-- Example 6.3.5 (13): the table entry `α + β = β`. -/
theorem example_6_3_5_add_alpha_beta :
    cosetSixZero + cosetSixOne = cosetSixOne :=
  quotientSixModThree_add_cosetSixZero_cosetSixOne

/-- Example 6.3.5 (14): the table entry `α + γ = γ`. -/
theorem example_6_3_5_add_alpha_gamma :
    cosetSixZero + cosetSixTwo = cosetSixTwo :=
  quotientSixModThree_add_cosetSixZero_cosetSixTwo

/-- Example 6.3.5 (15): the table entry `β + α = β`. -/
theorem example_6_3_5_add_beta_alpha :
    cosetSixOne + cosetSixZero = cosetSixOne :=
  quotientSixModThree_add_cosetSixOne_cosetSixZero

/-- Example 6.3.5 (16): the table entry `β + β = γ`. -/
theorem example_6_3_5_add_beta_beta :
    cosetSixOne + cosetSixOne = cosetSixTwo :=
  quotientSixModThree_add_cosetSixOne_cosetSixOne

/-- Example 6.3.5 (17): the table entry `β + γ = α`. -/
theorem example_6_3_5_add_beta_gamma :
    cosetSixOne + cosetSixTwo = cosetSixZero :=
  quotientSixModThree_add_cosetSixOne_cosetSixTwo

/-- Example 6.3.5 (18): the table entry `γ + α = γ`. -/
theorem example_6_3_5_add_gamma_alpha :
    cosetSixTwo + cosetSixZero = cosetSixTwo :=
  quotientSixModThree_add_cosetSixTwo_cosetSixZero

/-- Example 6.3.5 (19): the table entry `γ + β = α`. -/
theorem example_6_3_5_add_gamma_beta :
    cosetSixTwo + cosetSixOne = cosetSixZero :=
  quotientSixModThree_add_cosetSixTwo_cosetSixOne

/-- Example 6.3.5 (20): the table entry `γ + γ = β`. -/
theorem example_6_3_5_add_gamma_gamma :
    cosetSixTwo + cosetSixTwo = cosetSixOne :=
  quotientSixModThree_add_cosetSixTwo_cosetSixTwo

/-- Example 6.3.5 (21): for every two cosets, the sum of any element of the first and any element
of the second lies in the same coset, independently of the representatives (Theorem 6.16). -/
theorem example_6_3_5_add_wellDefined {a a' b b' : ZMod 6}
    (ha : cosetSix a = cosetSix a') (hb : cosetSix b = cosetSix b') :
    cosetSix (a + b) = cosetSix (a' + b') :=
  quotientSixModThree_add_wellDefined ha hb

/-- Example 6.3.5 (22): replacing `α`, `β`, `γ` by the classes of `0`, `1`, `2` modulo `3`
turns the addition table of `G / H` into the addition table of `Z_3`: the renaming equivalence is
additive. -/
theorem example_6_3_5_add (x y : quotientSixModThree) :
    quotientSixModThreeEquivZModThree (x + y) =
      quotientSixModThreeEquivZModThree x + quotientSixModThreeEquivZModThree y :=
  map_add quotientSixModThreeEquivZModThree x y

end Ch6

end
