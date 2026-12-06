/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_1_2_StarGroup
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Exercise 6.1.2: the group `{x ∈ ℝ : x > 1}` under `a ⋆ b = ab - a - b + 2`

Shoup, Exercise 6.1.2 (printed as EXERCISE 6.2): let `G := {x ∈ ℝ : x > 1}` and define
`a ⋆ b := ab - a - b + 2`. The source asks to show that (a) `G` is closed under `⋆` and that
(b) `G` under `⋆` forms an abelian group.

The source-facing entries below are thin: the carrier `Ch6.StarCarrier`, the concrete operation
`Ch6.star`, and the transported abelian-group structure `Ch6.instStarCommGroup` live in the
foundation module `Ch6.Exercise_6_1_2_StarGroup`, which this file imports. Clause (a) is the
closure lemma `Ch6.star_mem`, and clause (b) is the canonical `CommGroup` instance together with
the operation/identity/inverse/commutativity companions and the isomorphism `Ch6.starEquivMul` to
the positive reals.
-/

public section

namespace Ch6

/-- Exercise 6.1.2 (1): the set `G = {x ∈ ℝ : x > 1}` is closed under the operation
`a ⋆ b := ab - a - b + 2`, i.e. `1 < a` and `1 < b` imply `1 < a ⋆ b`. Restatement of the
foundation lemma `Ch6.star_mem`. -/
theorem star_mem_closed (a b : ℝ) (ha : 1 < a) (hb : 1 < b) : 1 < Ch6.star a b :=
  Ch6.star_mem a b ha hb

/-- Exercise 6.1.2 (2): the set `G = {x ∈ ℝ : x > 1}` under the operation
`a ⋆ b := ab - a - b + 2` forms an abelian group. The abelian-group structure is the canonical
transported instance `Ch6.instStarCommGroup : CommGroup Ch6.StarCarrier`, whose multiplication is
`Ch6.star` (`Ch6.star_mul_apply`), whose identity is `2` (`Ch6.star_one_val`), whose inverse is
`a ↦ 1 + (a - 1)⁻¹` (`Ch6.star_inv_val`), and which is commutative (`Ch6.star_comm`); the
translation `Ch6.starEquivMul : Ch6.StarCarrier ≃* {y ∈ ℝ : 0 < y}` records the isomorphism to
the positive reals. -/
theorem star_isAbelianGroup :
    ∀ a b : Ch6.StarCarrier, a * b = b * a :=
  Ch6.star_comm

end Ch6

end

-- Canonical mathlib owners and the foundation API reused by Exercise 6.1.2: the positive-reals
-- `CommGroup`, the translation `Equiv.addRight`, structure transfer `Equiv.commGroup`, the carrier
-- and operation, the transported abelian-group instance, and the bridge/isomorphism companions.
#check @Positive.instCommGroupSubtypeLtOfNat
#check @Equiv.addRight
#check @Equiv.commGroup
#check @Ch6.StarCarrier
#check @Ch6.star
#check @Ch6.star_mem
#check @Ch6.starEquiv
#check @Ch6.instStarCommGroup
#check @Ch6.star_mul_apply
#check @Ch6.star_one_val
#check @Ch6.star_inv_val
#check @Ch6.star_comm
#check @Ch6.starEquivMul
