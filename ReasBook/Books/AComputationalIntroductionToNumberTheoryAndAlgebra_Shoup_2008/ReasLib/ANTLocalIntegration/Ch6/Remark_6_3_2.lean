/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Remark_6_3_2_KleinQuotient

/-!
# Remark 6.3.2: `Z*_15 / (Z*_15)²` is a "renaming" of `Z₂ × Z₂`

Shoup, Remark 6.3.2 (closing Example 6.33). The multiplicative group `Z*_15 = (ZMod 15)ˣ` of order
`8` has square subgroup `(Z*_15)² = {x² : x ∈ Z*_15}` of order `2`, so the quotient
`Z*_15 / (Z*_15)²` has order `4`, with cosets `α00 := (Z*_15)²`, `α01 := [-1](Z*_15)²`,
`α10 := [2](Z*_15)²`, `α11 := [-2](Z*_15)²` and the displayed `2 × 2` multiplication table. The
source remarks that "this group is essentially just a 'renaming' of the additive group
`Z₂ × Z₂`".

Following the source's own gloss (`Proposition 6.4.1`: a group isomorphism is "essentially just a
'renaming' of the elements of `G` as elements of `G'`"), the remark is formalized as the
existence of
a group isomorphism between the multiplicative quotient `Z*_15 / (Z*_15)²` and the multiplicative
presentation `Multiplicative (ZMod 2 × ZMod 2)` of `Z₂ × Z₂`. The reusable abstract core — a finite
abelian group with index-`4` square subgroup and exponent dividing `2` has a Klein-four quotient —
lives in `Ch6.Remark_6_3_2_KleinQuotient`, together with the order/exponent and membership bridges
recovering the source's four-coset table.
-/

public section

namespace Ch6

/-- Remark 6.3.2: the quotient group `Z*_15 / (Z*_15)²` is "essentially just a 'renaming' of" the
additive group `Z₂ × Z₂`, formalized as the existence of a group isomorphism
`Multiplicative (ZMod 2 × ZMod 2) ≃* Z*_15 ⧸ (Z*_15)²`. This is the abstract core
`squareQuotient_mulEquiv_klein` specialized to `G = Z*_15`: the four cosets
`α00 = (Z*_15)²`, `α01 = [-1]·(Z*_15)²`, `α10 = [2]·(Z*_15)²`, `α11 = [-2]·(Z*_15)²` of the
multiplication table correspond to the four elements of `Z₂ × Z₂`. -/
theorem unitsFifteenQuotient_squares :
    Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* unitsFifteen ⧸ squares) :=
  sorry

end Ch6

end

-- Canonical mathlib owners and the new source-facing entry of Remark 6.3.2.
#check @IsAddKleinFour
#check @IsKleinFour.nonempty_mulEquiv
#check @Subgroup.square
#check @Subgroup.index
#check @Monoid.exponent_prod
#check @Ch6.unitsFifteenQuotient_squares
