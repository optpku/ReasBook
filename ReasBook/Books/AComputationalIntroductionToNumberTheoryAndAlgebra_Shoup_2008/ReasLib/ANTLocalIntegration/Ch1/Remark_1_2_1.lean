/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Remark 1.2.1: all ideals of `ℤ` are principal

The source remark observes that Examples 1.2.2 and 1.2.3 produced principal ideals on
closer inspection, and that this is no accident: every ideal of `ℤ` is principal.

The canonical owner of "all ideals are principal" is the class `IsPrincipalIdealRing`, which
mathlib obtains for `ℤ` from the Euclidean structure (`Int.euclideanDomain`) via
`EuclideanDomain.to_principal_ideal_domain`. Individual ideals of `ℤ` are principal by
`Submodule.IsPrincipal`. Here `dℤ` denotes `Ideal.span ({d} : Set ℤ)` (Definition 1.2.2).
Uniqueness of the nonnegative generator belongs to Theorem 1.6 and is not asserted here.
-/

public section

namespace Int

/-- Remark 1.2.1: every ideal of `ℤ` is principal. The previous two examples produced
principal ideals not by accident; the source's Theorem 1.6 then establishes existence and
uniqueness of a nonnegative generator, which is not re-stated here. -/
theorem isPrincipal_ideal (I : Ideal ℤ) : I.IsPrincipal :=
  sorry

end Int

-- Canonical mathlib API underlying Remark 1.2.1: `ℤ` is a principal ideal ring because it is a
-- Euclidean domain, "principal" is `Submodule.IsPrincipal`, and an ideal is spanned by its
-- generator.
#check IsPrincipalIdealRing
#check isPrincipalIdealRing_iff
#check IsPrincipalIdealRing.principal
#check EuclideanDomain.to_principal_ideal_domain
#check Submodule.IsPrincipal
#check Submodule.IsPrincipal.generator
#check Submodule.IsPrincipal.span_singleton_generator
#check Int.natAbs

end
