/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_6_1_Congruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_6_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.RationalReconstruction

/-!
# Remark 4.6.1 (source §4.6): rational reconstruction is unique only up to scale

Source passage (Shoup, §4.6, opening prose, immediately before Theorem 4.8):

> In the previous section, we saw how to apply the extended Euclidean algorithm to obtain an
> effective version of Thue's lemma. ... In this section, we first prove a corresponding
> uniqueness theorem, under the assumption that the area of the rectangle is not too large; of
> course, if `r ≡ b * t (mod n)`, then for any non-zero integer `q`, we also have
> `r * q ≡ b * (t * q) (mod n)`, and so we can only hope to guarantee that the ratio `r / t` is
> unique.

The remark introduces no new object; its single concrete mathematical claim is the scaling
congruence, stated as the declaration `RationalReconstruction.modEq_mul_of_modEq` in
`Ch4.Remark_4_6_1_Congruence`.

The two results the prose recalls or announces are not restated but pinned to their canonical
owners:

* the effective Thue lemma's existence data `RationalReconstruction.ThueCongruenceWitness`
  (`Ch4.Assumption_4_6_1`);
* the announced uniqueness theorem in cross-multiplied form
  `RationalReconstruction.eq_ratio_of_modEq` and in the literal ratio form
  `RationalReconstruction.divInt_eq_of_modEq`
  (`ReasLib.NumberTheory.RationalReconstruction`, labeled Theorem 4.6.1).
-/

/-
Remark 4.6.1: the scaling observation. If `r ≡ b * t [ZMOD n]` and `q ≠ 0`, then
`r * q ≡ b * (t * q) [ZMOD n]`, so only the ratio `r / t` can be unique.
-/
#check (RationalReconstruction.modEq_mul_of_modEq :
  (n b r t q : ℤ) → r ≡ b * t [ZMOD n] → q ≠ 0 → r * q ≡ b * (t * q) [ZMOD n])

/-
Remark 4.6.1: the effective Thue lemma recalled by the prose — the bundled existence, under the
effective hypothesis of Assumption 4.6.1, of a pair `(r, t)` with `r ≡ b * t (mod n)` inside the
prescribed rectangle.
-/
#check (RationalReconstruction.ThueCongruenceWitness)

/-
Remark 4.6.1: the announced uniqueness theorem of Theorem 4.6.1, cross-multiplied form
`r * t' = r' * t` forced by the rectangle and the size condition `2 * r* * t* < |n|`.
-/
#check (RationalReconstruction.eq_ratio_of_modEq)

/-
Remark 4.6.1: the announced uniqueness theorem in the source's literal ratio form,
`(r : ℚ) / t = (r' : ℚ) / t'`.
-/
#check (RationalReconstruction.divInt_eq_of_modEq)
