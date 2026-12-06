/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

/-!
# Remark 8.7.1: constructions of pairwise independent and universal hash families

After the introductory prose of §8.7 has defined hash functions, pairwise independence, and
universality, the source opens the constructions part of the section with a single transitional
sentence: *"We now present several constructions of pairwise independent and universal families of
hash functions."* It asserts no proposition and introduces no new object; it points forward to
Examples 8.36–8.39, the linear, higher-degree, and modulo-`m` constructions.

The notions the remark names already have reusable owners in this repository, so this remark is
pure canonical reuse: a *pairwise independent family of hash functions* is
`HashFamily.IsPairwiseIndependent` (with its concrete count owner `HashFamily.pairFiber`), and a
*universal family of hash functions* is the `1 / |T|` case of the ε-almost universal notion
`HashFamily.IsAlmostUniversal` (with its concrete count owner `HashFamily.collisionFiber`). The
family realizing the construction pointed at by this remark is `HashFamily.phi`. The labeled main
entry is therefore the `#check` block below; no new declaration, instance, or sibling foundation
module is warranted, and creating a fresh universal-family owner here would wrongly pre-empt the
§8.7 introductory prose that actually defines it.
-/

public section

open HashFamily

/-
Remark 8.7.1. We now present several constructions of pairwise independent and universal families
of hash functions.

Faithful readings of the two notions named by the remark, both already owned here:
* "pairwise independent family of hash functions" is `HashFamily.IsPairwiseIndependent Φ`, whose
  specification `HashFamily.isPairwiseIndependent_iff` unfolds it to the division-free joint
  uniformity law `|T| ^ 2 * #(pairFiber Φ s s' t t') = |R|` for all `s ≠ s'` and all value pairs.
* "universal family of hash functions" is the `ε = 1 / |T|` instance of
  `HashFamily.IsAlmostUniversal Φ ε`, whose specification `HashFamily.isAlmostUniversal_iff`
  unfolds it to the collision bound `#(collisionFiber Φ s s') ≤ ε * |R|` for all `s ≠ s'`; the
  transport surface is `HashFamily.IsAlmostUniversal.mono`.
* `HashFamily.phi` is the modulo-linear family of Example 8.37 / Exercise 8.7.1 that this remark
  points at.
-/
#check @HashFamily.IsPairwiseIndependent
#check @HashFamily.isPairwiseIndependent_iff
#check @HashFamily.pairFiber
#check @HashFamily.IsAlmostUniversal
#check @HashFamily.isAlmostUniversal_iff
#check @HashFamily.IsAlmostUniversal.mono
#check @HashFamily.phi
