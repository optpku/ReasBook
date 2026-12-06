/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.GroupWithZero.Associated

/-!
# Definition 16.16.1: irreducible elements of an integral domain

Source (Shoup §16.9; the printed numbering there is 16.33, the pipeline label is kept verbatim):
throughout this section `D` denotes an integral domain, `a` and `b` are *associate* when
`a = u * b` for a unit `u` (equivalently `a ∣ b` and `b ∣ a`), and a non-zero element
`p ∈ D` is *irreducible* if it is not a unit and all divisors of `p` are associate to `1` or to
`p`. Equivalently, a non-zero, non-unit `p ∈ D` is irreducible if and only if it cannot be
expressed as `p = a * b` where neither `a` nor `b` is a unit.

Translation bridges: "unit" is `IsUnit`, "associate" is `Associated` (`Associated a b` asserts
`a * u = b` for a unit `u`), and "irreducible" is the canonical mathlib owner `Irreducible`,
already stated in the second, non-unit-factorization form. The integral-domain setting
"`D` denotes an integral domain" is supplied ambiently by `[CommRing D] [IsDomain D]`, as in
`Ch16/Definition_16_17_1.lean`. The source's remark that associateness is equivalent to mutual
divisibility is mathlib's `dvd_dvd_iff_associated` (in a domain).

The book's divisor formulation is recovered as the bridge below; no new root owner is introduced.
-/

public section

variable {D : Type u} [CommRing D] [IsDomain D]

/-- Definition 16.16.1 (1): the book's divisor definition of irreducibility, expressed over the
canonical owner `Irreducible`. The right-hand side is the source's definitional clause
"`p` is non-zero, not a unit, and all divisors of `p` are associate to `1` or to `p`"; the
condition `p ≠ 0` is a source condition and belongs to the characterization, not merely to
the hypothesis (at `p = 0` the divisor clause alone holds vacuously, since `0 ∣ d` for all `d`
and `Associated 1 d` fails only for non-units, so without it the equivalence fails).

Forward: `Irreducible.dvd_iff` gives `d ∣ p ↔ IsUnit d ∨ Associated p d`, and
`associated_one_iff_isUnit` identifies "associate to `1`" with "is a unit". -/
theorem irreducible_iff_forall_dvd_associated_one_or_self (p : D) :
    Irreducible p ↔
      p ≠ 0 ∧ ¬ IsUnit p ∧ ∀ d : D, d ∣ p → Associated 1 d ∨ Associated p d :=
  sorry

/-- Definition 16.16.1 (2): a non-zero, non-unit `p ∈ D` is irreducible if and only if
it cannot be expressed as `p = a * b` where neither `a` nor `b` is a unit. -/
theorem irreducible_iff_not_exists_nonunit_factorization {p : D} (hp0 : p ≠ 0) (hpu : ¬ IsUnit p) :
    Irreducible p ↔
      ¬ ∃ a b : D, ¬ IsUnit a ∧ ¬ IsUnit b ∧ p = a * b :=
  sorry

/-- Companion bridge for Definition 16.16.1 (1): for an irreducible `p`, "associate to `1`" is
the same as "a unit", matching the source's terminology. This is the source-adjacent form of
`associated_one_iff_isUnit`; the divisor hypothesis `d ∣ p` is not needed for it and is supplied
by the divisor characterization above where required. -/
theorem associated_one_iff_isUnit_of_irreducible {p d : D} (hp : Irreducible p) :
    Associated 1 d ↔ IsUnit d :=
  sorry

end

/-! ## Canonical owners of the source's notions (no new declaration) -/
-- Definition 16.16.1: canonical owner and characterizing lemmas.
#check @Irreducible
#check @irreducible_iff
#check @Irreducible.dvd_iff
#check @associated_one_iff_isUnit
#check @dvd_dvd_iff_associated
