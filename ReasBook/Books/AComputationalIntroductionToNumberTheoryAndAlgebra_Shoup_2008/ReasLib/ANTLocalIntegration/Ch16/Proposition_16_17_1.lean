/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_17_1_NegThree

/-!
# Irreducible factors of `4` in `ℤ[√-3]`

This file records the source's analysis of the two factorizations of `4` in the
coefficient ring `Zsqrtd (-3)`: the factors `2`, `1 + √-3`, and `1 - √-3` are
irreducible, `2` is not associate to either conjugate factor, and hence the two
factorizations are not the same up to associates and reordering.
-/

public section

namespace Proposition16_17_1

open Example16_17_1

/-- Proposition 16.17.1 (1): the element `2` is irreducible in `Zsqrtd (-3)`. -/
theorem irreducible_two : Irreducible (2 : Zsqrtd (-3)) :=
  Example16_17_1.irreducible_two

/-- Proposition 16.17.1 (2): the element `1 + √-3` is irreducible in `Zsqrtd (-3)`. -/
theorem irreducible_one_add_sqrtNegThree :
    Irreducible ((1 : Zsqrtd (-3)) + Zsqrtd.sqrtd) :=
  Example16_17_1.irreducible_one_add_sqrtNegThree

/-- Proposition 16.17.1 (3): the element `1 - √-3` is irreducible in `Zsqrtd (-3)`. -/
theorem irreducible_one_sub_sqrtNegThree :
    Irreducible ((1 : Zsqrtd (-3)) - Zsqrtd.sqrtd) :=
  Example16_17_1.irreducible_one_sub_sqrtNegThree

/-- Proposition 16.17.1 (4): `2` is not associate to `1 + √-3` in `Zsqrtd (-3)`. -/
theorem not_associated_two_one_add_sqrtNegThree :
    ¬ Associated (2 : Zsqrtd (-3)) ((1 : Zsqrtd (-3)) + Zsqrtd.sqrtd) :=
  Example16_17_1.not_associated_two_one_add_sqrtNegThree

/-- Proposition 16.17.1 (5): `2` is not associate to `1 - √-3` in `Zsqrtd (-3)`. -/
theorem not_associated_two_one_sub_sqrtNegThree :
    ¬ Associated (2 : Zsqrtd (-3)) ((1 : Zsqrtd (-3)) - Zsqrtd.sqrtd) :=
  Example16_17_1.not_associated_two_one_sub_sqrtNegThree

/-- Proposition 16.17.1 (6): the two factor multisets `{2, 2}` and `{1 + √-3, 1 - √-3}` of `4`
are not related componentwise by associativity, i.e. the two factorizations of `4`
differ even up to associates and reordering. -/
theorem factorizations_not_associated :
    ¬ Multiset.Rel Associated ({(2 : Zsqrtd (-3)), 2} : Multiset (Zsqrtd (-3)))
      {((1 : Zsqrtd (-3)) + Zsqrtd.sqrtd), ((1 : Zsqrtd (-3)) - Zsqrtd.sqrtd)} :=
  sorry

/-- Proposition 16.17.1 (7): the factorization `4 = 2 * 2` in `Zsqrtd (-3)`. -/
theorem four_eq_two_mul_two : (4 : Zsqrtd (-3)) = 2 * 2 :=
  Example16_17_1.four_eq_two_mul_two

/-- Proposition 16.17.1 (8): the factorization `4 = (1 + √-3) * (1 - √-3)` in `Zsqrtd (-3)`. -/
theorem four_eq_one_add_mul_one_sub :
    (4 : Zsqrtd (-3)) = ((1 : Zsqrtd (-3)) + Zsqrtd.sqrtd) *
      ((1 : Zsqrtd (-3)) - Zsqrtd.sqrtd) :=
  Example16_17_1.four_eq_one_add_mul_one_sub

end Proposition16_17_1

end
