/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_4_10
public import Mathlib.Data.ZMod.Basic

/-!
# Exercise 6.4.11: Theorem 6.10 from Exercise 6.4.10 and Theorem 6.9

Shoup, Exercise 6.4.11 (printed as Exercise 6.32): use the previous exercise (Exercise 6.31,
formalized here as `Ch6.Exercise_6_4_10`), together with Theorem 6.9 (formalized here as
`Ch6.Theorem_6_2_3`), to get a short proof of Theorem 6.10 (formalized here as
`Ch6.Theorem_6_2_4`).

Translation. The exercise asserts no new mathematics; it prescribes a proof route for the
classification of subgroups of `ZMod n`. Both clauses of Theorem 6.10 are already owned by
`Ch6.zmod_zmultiples_positive_divisor_unique` and `Ch6.zmod_zmultiples_subset_iff`, so this item
only records a labeled reuse of those canonical owners. `dZ_n` is the bundled subgroup
`AddSubgroup.zmultiples (d : ZMod n)`.
-/

public section

namespace Ch6

/-
Exercise 6.4.11: canonical Theorem 6.10 anchors reused by this exercise, together with the
Theorem 6.9 classification of subgroups of `ℤ` used by the intended proof route.
-/
-- Exercise 6.4.11 (1): existence and uniqueness of a positive divisor `d` of `n` with `G = dZ_n`.
#check zmod_zmultiples_positive_divisor_unique
-- Exercise 6.4.11 (2): `d₁Z_n ≤ d₂Z_n` if and only if `d₂ ∣ d₁`.
#check zmod_zmultiples_subset_iff
-- Theorem 6.9: classification of subgroups of `ℤ` up to the nonnegative generator.
#check eq_zmultiples_of_nonneg
#check zmultiples_subset_iff
-- Exercise 6.4.10: subgroups containing the kernel correspond to subgroups of the image.
#check corrOrderIso

/-- Under the subgroup correspondence for reduction modulo `n`, the subgroup `dℤ` goes to
`dℤₙ` whenever `d ∣ n`. Integer subgroup classification then gives the modular classification. -/
theorem zmod_reduction_subgroup_correspondence (n d : ℕ) (h : d ∣ n) :
    (Int.castAddHom (ZMod n)).ker ≤ AddSubgroup.zmultiples (d : ℤ) ∧
      (AddSubgroup.zmultiples (d : ℤ)).map (Int.castAddHom (ZMod n)) =
        AddSubgroup.zmultiples (d : ZMod n) :=
  sorry

end Ch6

end
