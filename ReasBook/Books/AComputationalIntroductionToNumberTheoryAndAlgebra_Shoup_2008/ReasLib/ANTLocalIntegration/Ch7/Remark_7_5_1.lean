/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_1
public import Mathlib.RingTheory.Ideal.Operations

public section

/-!
# Remark 7.5.1: commutativity, negation, and integer ideals

Shoup, §7.3 Ideals and quotient rings (Remark 7.5.1), following Definition 7.5.1:

* Since `R` is commutative, the condition `a * r ∈ I` is equivalent to `r * a ∈ I`.
* The condition `-a ∈ I` is redundant: it is implied by `a * r ∈ I` with `r := -1`.
* For `R = ℤ` this definition of an ideal is consistent with §1.2.

The canonical owner is mathlib's `Ideal R` (Definition 7.5.1). In a commutative ring every ideal is
two-sided (mathlib instance `Ideal.IsTwoSided` from `[CommRing R]`), so both
`Ideal.mul_mem_left` and `Ideal.mul_mem_right` are available; negation closure is
`Submodule.neg_mem` because ideals are additive subgroups. The integer consistency clause is the
set-level bridge `Int.isIdeal_iff_exists_ideal` between the §1.2 predicate `Int.IsIdeal` and the
carriers of bundled ideals `Ideal ℤ`.
-/

universe u

variable {R : Type u}

namespace Ideal

/-- Remark 7.5.1 (1): in a commutative ring `R`, for an ideal `I` and `a r : R`, the conditions
`a * r ∈ I` and `r * a ∈ I` are equivalent. -/
theorem mul_mem_iff_comm [CommRing R] (I : Ideal R) (a r : R) :
    a * r ∈ I ↔ r * a ∈ I := sorry

/-- Remark 7.5.1 (2): in a commutative ring the negation condition `-a ∈ I` is redundant, since it
is implied by the condition `a * r ∈ I` with `r := -1`. -/
theorem neg_mem_redundant [CommRing R] (I : Ideal R) (a : R) :
    a * -1 ∈ I → -a ∈ I := sorry

end Ideal

end

/-! Remark 7.5.1 (3): the §1.2 predicate `Int.IsIdeal` on subsets of `ℤ` agrees with the carriers
of bundled ideals `J : Ideal ℤ`; this is the source's consistency claim with §1.2, expressed by
the canonical bridge already owned by `Ch1.Definition_1_2_1`. -/
#check @Int.isIdeal_iff_exists_ideal
