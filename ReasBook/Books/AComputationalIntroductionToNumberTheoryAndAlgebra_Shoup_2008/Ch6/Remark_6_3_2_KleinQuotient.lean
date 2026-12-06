/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Index
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_2_7_Power

/-!
# Remark 6.3.2: the square quotient `Z*_15 / (Z*_15)²` is the Klein four group

Reusable foundation for Shoup, Remark 6.3.2 (closing Example 6.33). The multiplicative group
`Z*_15 = (ZMod 15)ˣ` has order `8` and its square subgroup `(Z*_15)² = {x² : x ∈ Z*_15}` has order
`2`, so the quotient `Z*_15 / (Z*_15)²` has order `4`, with cosets `α00, α01, α10, α11` displayed
in a `2 × 2` multiplication table. The source notes that this quotient group "is essentially just a
'renaming' of" the additive group `Z₂ × Z₂`.

The informal phrase "renaming" is made precise by a *group isomorphism*, following the source's own
gloss (`Proposition 6.4.1`: an isomorphism `ρ : G → G'` is "essentially just a 'renaming' of the
elements of `G` as elements of `G'`"). The abstract core is
`quotient_isKleinFour_of_index_four`: a finite abelian group `G` whose square subgroup has index
`4` and exponent dividing `2` has a Klein-four quotient `G ⧸ square G`, hence
`Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* G ⧸ square G)` by `IsKleinFour.nonempty_mulEquiv`.
The textbook instance is the concrete `Z*_15` quotient entry `unitsFifteenQuotient_squares`, with
the order/exponent bridges `card_unitsFifteenQuotient_squares` and
`exponent_unitsFifteenQuotient_squares` recovering the source's four-element, exponent-two table.
-/

public section

universe u

namespace Ch6

/-- The unit group `Z*_15 = (ZMod 15)ˣ` of the ring `ZMod 15`, a finite multiplicative group of
order `8`. This is the ambient group of Example 6.33 and Remark 6.3.2. -/
abbrev unitsFifteen : Type := (ZMod 15)ˣ

/-- The square subgroup `(Z*_15)²` of `Z*_15`, i.e. the subgroup of squares `{x² : x ∈ Z*_15}`. It
is the mathlib owner `Subgroup.square` specialized to the commutative group `Z*_15`. -/
def squares : Subgroup unitsFifteen :=
  Subgroup.square unitsFifteen

/-- Remark 6.3.2 (membership form): an element `x` of `Z*_15` lies in `(Z*_15)²` exactly when it is
a square of another element of `Z*_15`, the source's set-builder reading `{β² : β ∈ Z*_15}`. -/
theorem mem_squares_unitsFifteen (x : unitsFifteen) :
    x ∈ squares ↔ IsSquare x :=
  sorry

/-- Remark 6.3.2 (agreement form): the canonical square subgroup `(Z*_15)²` agrees with the
`2`-nd power subgroup `2Z*_15 = powSubgroupFifteen 2` of `Z*_15` already owned by Example 6.2.7, i.e. the
two formalizations of the source's set `{β² : β ∈ Z*_15}` coincide. -/
theorem squares_eq_powSubgroup_two : squares = powSubgroupFifteen 2 :=
  sorry

/-- Remark 6.3.2 (order form, abstract core): for a finite abelian group `G` whose square subgroup
has index `4`, the quotient `G ⧸ square G` has order `4`, matching the four cosets `α00, α01, α10,
α11` of Example 6.33. -/
theorem card_squareQuotient_of_index_four {G : Type u} [CommGroup G] [Fintype G]
    (h4 : (Subgroup.square G).index = 4) :
    Nat.card (G ⧸ Subgroup.square G) = 4 :=
  sorry

/-- Remark 6.3.2 (Klein-four form, abstract core): a finite abelian group `G` whose square subgroup
has index `4` and whose exponent divides `2` has a Klein-four quotient `G ⧸ square G`, i.e. every
element of the quotient is its own inverse and the quotient has exactly four elements, the
multiplicative table content of the source's `2 × 2` table. -/
theorem quotient_isKleinFour_of_index_four {G : Type u} [CommGroup G] [Fintype G]
    (h4 : (Subgroup.square G).index = 4) (h2 : Monoid.exponent G ∣ 2) :
    IsKleinFour (G ⧸ Subgroup.square G) :=
  sorry

/-- Remark 6.3.2 (isomorphism form, abstract core): a finite abelian group `G` whose square
subgroup has index `4` and whose exponent divides `2` has a quotient `G ⧸ square G` isomorphic to
the multiplicative presentation `Multiplicative (ZMod 2 × ZMod 2)` of `Z₂ × Z₂`. This is the
abstract
"renaming" statement of the remark. -/
theorem squareQuotient_mulEquiv_klein {G : Type u} [CommGroup G] [Fintype G]
    (h4 : (Subgroup.square G).index = 4) (h2 : Monoid.exponent G ∣ 2) :
    Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* G ⧸ Subgroup.square G) :=
  sorry

/-- Remark 6.3.2 (order form, concrete): the quotient `Z*_15 / (Z*_15)²` has order `4`, matching the
four cosets `α00, α01, α10, α11` displayed in Example 6.33. -/
theorem card_unitsFifteenQuotient_squares :
    Nat.card (unitsFifteen ⧸ squares) = 4 :=
  sorry

/-- Remark 6.3.2 (exponent form, concrete): the quotient `Z*_15 / (Z*_15)²` has exponent `2`, i.e.
every coset squares to the identity coset, the Klein-four invariant of the displayed multiplication
table. -/
theorem exponent_unitsFifteenQuotient_squares :
    Monoid.exponent (unitsFifteen ⧸ squares) = 2 :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Remark 6.3.2: the Klein four class and its abstract
-- isomorphism, the square subgroup of a commutative group, the quotient group and its order as an
-- index, and the quotient-exponent divisibility law.
#check @IsAddKleinFour
#check @IsKleinFour
#check @IsKleinFour.nonempty_mulEquiv
#check @Subgroup.square
#check @Subgroup.mem_square
#check @Subgroup.index_eq_card
#check @Monoid.exponent_prod
#check @Group.exponent_quotient_dvd
#check @Ch6.unitsFifteen
#check @Ch6.squares
#check @Ch6.mem_squares_unitsFifteen
#check @Ch6.squares_eq_powSubgroup_two
#check @Ch6.card_squareQuotient_of_index_four
#check @Ch6.quotient_isKleinFour_of_index_four
#check @Ch6.squareQuotient_mulEquiv_klein
#check @Ch6.card_unitsFifteenQuotient_squares
#check @Ch6.exponent_unitsFifteenQuotient_squares
