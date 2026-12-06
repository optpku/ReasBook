/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.Associated

/-!
# Theorem 1.2.1: ideals of `ℤ` have a unique nonnegative generator

The source theorem (numbered Theorem 1.6 in the source text) states: let `I` be an ideal of `ℤ`;
then there exists a unique non-negative integer `d` with `I = dℤ`.

Following Definition 1.2.2, `dℤ` is the canonical principal ideal
`Ideal.span ({(d : ℤ)} : Set ℤ)`. The conclusion is stated with bounded unique existence over
`ℕ`, which builds the nonnegativity into the quantifier: over `ℤ` the generators `d` and `-d`
span the same ideal, so uniqueness only holds after passing to the natural-number
representative. The zero ideal is covered with `d = 0`.

The proof's smallest-positive-element construction is not encoded as data; existence comes from
`Submodule.IsPrincipal` (via `Int.euclideanDomain` and
`EuclideanDomain.to_principal_ideal_domain`, see Remark 1.2.1), and uniqueness from
`Int.span_natAbs` together with `Int.natAbs_eq_iff_associated`.
-/

public section

namespace Int

/-- Theorem 1.2.1: every ideal `I` of `ℤ` has a unique nonnegative integer generator `d`, in the
sense that `I = dℤ = Ideal.span ({(d : ℤ)} : Set ℤ)`. Source numbering: Theorem 1.6. -/
theorem existsUnique_nonneg_generator (I : Ideal ℤ) :
    ∃! d : ℕ, I = Ideal.span ({(d : ℤ)} : Set ℤ) :=
  by
    let g := Submodule.IsPrincipal.generator I
    have hg : I = Ideal.span ({(g.natAbs : ℤ)} : Set ℤ) :=
      (Ideal.span_singleton_generator I).symm.trans (Int.span_natAbs g).symm
    refine ⟨g.natAbs, hg, fun d hd => ?_⟩
    have h := Ideal.span_singleton_eq_span_singleton.mp (hd.symm.trans hg)
    exact Int.natAbs_eq_iff_associated.mpr h

end Int

-- Canonical mathlib API underlying Theorem 1.2.1: `ℤ` is a principal ideal ring, every ideal is
-- spanned by its principal generator, equal singleton-generated ideals have associated
-- generators, and `natAbs` picks the nonnegative representative.
#check IsPrincipalIdealRing.principal
#check EuclideanDomain.to_principal_ideal_domain
#check Submodule.IsPrincipal.generator
#check Submodule.IsPrincipal.span_singleton_generator
#check Ideal.span_singleton_eq_span_singleton
#check Int.span_natAbs
#check Int.natAbs_eq_iff_associated

end
