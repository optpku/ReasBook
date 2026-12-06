/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_2_3

/-!
# Example 7.2.18: `{0_R}` is not a subring of a nontrivial ring

Shoup, Example 7.27 (carried under this item's label `Example 7.2.18`): if `R` is a nontrivial ring
then the set `{0_R}` is not a subring of `R`. It satisfies the first two clauses of the definition of
a subring (it is an additive subgroup, and it is closed under multiplication), but it fails the
third clause `1_R ∈ S`: since `R` is nontrivial, `1_R ≠ 0_R`, so `1_R ∉ {0_R}`.

The canonical owner is mathlib's bundled `Subring R`, whose fields are exactly the three clauses of
`Definition 7.2.3`: `Subring.toAddSubgroup` is clause (i), `Subring.mul_mem` is clause (ii), and
`Subring.one_mem` is clause (iii). The main statement below reads "is not a subring" as "there is no
`Subring R` whose carrier is `{0_R}`", which is the literal content of the source and does not
presuppose any particular candidate bundling. The companion declarations record the positive
(i)+(ii) content for the candidate `{0_R}` and separate the source's candidate from the *trivial*
subring `⊥`, whose carrier is the range of `ℤ → R` (`Subring.coe_bot`), not `{0_R}` in general.
-/

public section

universe u

namespace Ch7

/-- **Example 7.2.18**: suppose `R` is a nontrivial ring. Then the set `{0_R}` is not a subring of
`R`: no subring of `R` has carrier equal to `{0_R}`. The failing clause is `1_R ∈ S`, the third
clause of the subring definition, since `1_R ≠ 0_R`. -/
theorem example_7_2_18_zero_not_subring {R : Type u} [Ring R] [Nontrivial R] :
    ¬ ∃ S : Subring R, (S : Set R) = {0} :=
  sorry

/-- The source's "although it satisfies the first two requirements of the definition of a subring"
clause for the candidate `{0_R}`: the singleton `{0_R}` contains `0_R` and is closed under addition,
negation, and multiplication, i.e. clauses (i) and (ii) hold. This records the half of the example
that is *not* the obstruction. -/
theorem example_7_2_18_zero_isAddSubgroup_and_mul_mem {R : Type u} [Ring R] :
    (0 : R) ∈ ({0} : Set R) ∧
      (∀ a ∈ ({0} : Set R), ∀ b ∈ ({0} : Set R),
        a + b ∈ ({0} : Set R) ∧ -a ∈ ({0} : Set R) ∧ a * b ∈ ({0} : Set R)) :=
  sorry

/-- The *trivial* subring `⊥` of `R` is not the source's candidate `{0_R}`: its carrier is the
range of `ℤ → R` (`Subring.coe_bot`), which contains `1_R = (1 : ℤ) • 1_R` and hence is distinct
from `{0_R}` when `R` is nontrivial. This separates the canonical trivial subring owner from the
zero-singleton candidate. -/
theorem example_7_2_18_bot_ne_singleton_zero {R : Type u} [Ring R] [Nontrivial R] :
    ((⊥ : Subring R) : Set R) ≠ {0} :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.18, plus the source-facing bridge declarations.
#check @Subring
#check @Subring.one_mem
#check @Subring.mul_mem
#check @Subring.toAddSubgroup
#check @Subring.mem_bot
#check @Subring.coe_bot
#check @Nontrivial
#check @one_ne_zero
#check @Ch7.isSubring_iff
#check @Ch7.example_7_2_18_zero_not_subring
#check @Ch7.example_7_2_18_zero_isAddSubgroup_and_mul_mem
#check @Ch7.example_7_2_18_bot_ne_singleton_zero
