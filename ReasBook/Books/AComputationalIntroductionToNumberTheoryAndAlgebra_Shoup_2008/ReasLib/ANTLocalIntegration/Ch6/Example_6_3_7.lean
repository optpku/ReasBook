/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_7_Cosets

/-!
# Example 6.3.7: the quotient `Z*_5 / (Z*_5)^2` is a renaming of `Z₂`

Shoup, Example 6.34 (labelled Example 6.3.7 here), section 6.3 *Cosets and quotient groups*. As in
Example 6.27, the squares in `Z*_5 = (ZMod 5)ˣ` are `G^2 = {[±1]}`, so the quotient group
`G / G^2` has order `2`. The cosets are `α₀ := {[±1]}` and `α₁ := {[±2]}`, with multiplication table
`α₀ · α₀ = α₀`, `α₀ · α₁ = α₁`, `α₁ · α₀ = α₁`, `α₁ · α₁ = α₀`; thus `G / G^2` is a renaming of
`Z₂`.

The reusable owners `Ch6.quotientFiveMul`, `Ch6.cosetZero`, `Ch6.cosetOne` and their companion API
live in the flat sibling `Ch6.Example_6_3_7_Cosets`. Each labelled entry below is an atomic source
clause restated through those owners; `Ch6.equivAddZModTwo` and its apply lemmas give the `Z₂`
renaming.
-/

public section

namespace Ch6

/-- `Example 6.3.7 (1)`: the squares of `Z*_5` are `G^2 = {[±1]}`. -/
theorem example_6_3_7_squares :
    (powSubgroupFive 2 : Set (ZMod 5)ˣ) = {one5, negOne5} :=
  sorry

/-- `Example 6.3.7 (2)`: the quotient group `Z*_5 / (Z*_5)^2` has order `2`. -/
theorem example_6_3_7_card_quotient : Nat.card quotientFiveMul = 2 :=
  sorry

/-- `Example 6.3.7 (3)`: the coset `α₀ = {[±1]}`. -/
theorem example_6_3_7_cosetZero :
    {x : (ZMod 5)ˣ | QuotientGroup.mk x = cosetZero} = {one5, negOne5} :=
  sorry

/-- `Example 6.3.7 (4)`: the coset `α₁ = {[±2]}`. -/
theorem example_6_3_7_cosetOne :
    {x : (ZMod 5)ˣ | QuotientGroup.mk x = cosetOne} = {two5, -two5} :=
  sorry

/-- `Example 6.3.7 (5)`: the two named cosets `α₀` and `α₁` exhaust the quotient group. -/
theorem example_6_3_7_exhaustive (q : quotientFiveMul) :
    q = cosetZero ∨ q = cosetOne :=
  sorry

/-- `Example 6.3.7 (6)`: multiplication table entry `α₀ · α₀ = α₀`. -/
theorem example_6_3_7_cosetZero_mul_cosetZero : cosetZero * cosetZero = cosetZero :=
  sorry

/-- `Example 6.3.7 (7)`: multiplication table entry `α₀ · α₁ = α₁`. -/
theorem example_6_3_7_cosetZero_mul_cosetOne : cosetZero * cosetOne = cosetOne :=
  sorry

/-- `Example 6.3.7 (8)`: multiplication table entry `α₁ · α₀ = α₁`. -/
theorem example_6_3_7_cosetOne_mul_cosetZero : cosetOne * cosetZero = cosetOne :=
  sorry

/-- `Example 6.3.7 (9)`: multiplication table entry `α₁ · α₁ = α₀`. -/
theorem example_6_3_7_cosetOne_mul_cosetOne : cosetOne * cosetOne = cosetZero :=
  sorry

/-- `Example 6.3.7 (10)`: the monoid equivalence `equivAddZModTwo` with
`Multiplicative (ZMod 2)` — the source's identification of `Z*_5 / (Z*_5)^2` with `Z₂` — sends
`α₀` to the identity `1`. -/
theorem example_6_3_7_equiv_zmod_two_id : equivAddZModTwo cosetZero = 1 :=
  sorry

/-- `Example 6.3.7 (11)`: the monoid equivalence `equivAddZModTwo` sends `α₁` to the nonidentity
element `g₂`, so `α₀` and `α₁` stay distinct under the identification with `Z₂`. -/
theorem example_6_3_7_equiv_zmod_two_one : equivAddZModTwo cosetOne = g₂ :=
  sorry

end Ch6

end
