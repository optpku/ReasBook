/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_2_FiveCosets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Remark_6_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_7_Cosets

/-!
# Example 6.4.12: the three quotient groups of Examples 6.32–6.34

Shoup, Example 6.46 (labelled Example 6.4.12 here) records, as a worked application of the notion of
group isomorphism, three identifications of quotient groups with concrete finite groups:

- `G / H = Z_6 / 3G`, the quotient of Example 6.32 (`Ch6.quotientSixModThree`), is isomorphic to
  `Z₃` (`ZMod 3`);
- `Z*_15 / (Z*_15)²`, the quotient of Example 6.33 (`Ch6.unitsFifteen ⧸ Ch6.squares`), is
  isomorphic to `Z₂ × Z₂` (`Multiplicative (ZMod 2 × ZMod 2)`);
- `Z*_5 / (Z*_5)²`, the quotient of Example 6.34 (`Ch6.quotientFiveMul`), is isomorphic to `Z₂`
  (`Multiplicative (ZMod 2)`).

Each clause is stated as the existence of a bundled group equivalence; the concrete quotient owners
and the abstract Klein-four core are imported from the earlier items and are not redefined here.
-/

public section

namespace Ch6

/-- Example 6.4.12 (1): the quotient group `G / H = Z_6 / 3G` of Example 6.32 is isomorphic to
`Z₃ = ZMod 3`, formalized as the existence of an additive group equivalence
`ZMod 3 ≃+ Z_6 ⧸ 3G`. -/
theorem example_6_4_12_sixQuotient_iso_zmodThree :
    Nonempty (ZMod 3 ≃+ quotientSixModThree) :=
  sorry

/-- Example 6.4.12 (2): the quotient group `Z*_15 / (Z*_15)²` of Example 6.33 is isomorphic to
`Z₂ × Z₂`, formalized as the existence of a group equivalence
`Multiplicative (ZMod 2 × ZMod 2) ≃* Z*_15 ⧸ (Z*_15)²`. -/
theorem example_6_4_12_unitsFifteenQuotient_iso_klein :
    Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃* unitsFifteen ⧸ squares) :=
  sorry

/-- Example 6.4.12 (3): the quotient group `Z*_5 / (Z*_5)²` of Example 6.34 is isomorphic to
`Z₂`, formalized as the existence of a group equivalence
`Multiplicative (ZMod 2) ≃* Z*_5 ⧸ (Z*_5)²`. -/
theorem example_6_4_12_fiveQuotient_iso_zmodTwo :
    Nonempty (Multiplicative (ZMod 2) ≃* quotientFiveMul) :=
  sorry

end Ch6

end

-- Canonical mathlib owners and the earlier-item quotients used by Example 6.4.12.
#check @QuotientAddGroup.congr
#check @Int.quotientZMultiplesNatEquivZMod
#check @IsKleinFour.nonempty_mulEquiv
#check @Ch6.quotientSixModThree
#check @Ch6.unitsFifteen
#check @Ch6.squares
#check @Ch6.quotientFiveMul
