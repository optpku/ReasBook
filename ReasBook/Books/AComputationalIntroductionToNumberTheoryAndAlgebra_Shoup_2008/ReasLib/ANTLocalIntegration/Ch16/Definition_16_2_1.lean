/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Definition 16.2.1: subalgebras of an `R`-algebra `E`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 441.




The canonical owner of this notion is mathlib's bundled `Subalgebra R A`, whose fields supply the
subsemiring and `algebraMap`-membership conditions; `Subalgebra.toSubring` and
`Subalgebra.toSubmodule` project the two clauses "subring of `E`" and "submodule of `E`", and
`SubalgebraClass.toAlgebra` provides the second reading of `S` as an `R`-algebra in its own right.
This item records the source's literal closure-side definition as the predicate
`Subalgebra.IsSubalgebra` on a raw `Set A`, together with thin `_iff` bridges to the canonical owner
and labeled `#check` anchors for the reused mathlib API. No new owner or alias is introduced.
-/

public section

namespace Subalgebra

/-- Definition 16.2.1: a subset `S` of the `R`-algebra `E` is a subalgebra (over `R`) of `E` if it
contains `1_E` and is closed under addition, multiplication, and scalar multiplication. The
concrete clauses are the ones stated in the source; the "subring of `E`" part is exactly `1 ∈ S`
together with additive and multiplicative closure, and the "submodule of `E`" part is closure under
scalar multiplication `R × E → E`. -/
def IsSubalgebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Set A) : Prop :=
  ((1 : A) ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) ∧
    ∀ (c : R) (x : A), x ∈ S → c • x ∈ S

/-- Definition 16.2.1 (closure normal form): the source's closure predicate is equivalent to
additive and multiplicative closure together with membership of every scalar multiple
`algebraMap R A r = r • 1_E` of `1_E`. This is the normal form in which mathlib's `Subalgebra`
stores its defining data. -/
theorem isSubalgebra_iff {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Set A) :
    IsSubalgebra R A S ↔
      (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → x + y ∈ S) ∧
        (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → x * y ∈ S) ∧ ∀ r : R, algebraMap R A r ∈ S :=
  sorry

/-- Definition 16.2.1 (bundled form): the source's predicate holds of `S` exactly when `S` is the
underlying set of a bundled `Subalgebra R A`. This bridges the literal subset-side reading of the
source to the canonical mathlib owner. -/
theorem isSubalgebra_iff_exists {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]
    [Algebra R A] (S : Set A) :
    IsSubalgebra R A S ↔ ∃ s : Subalgebra R A, (s : Set A) = S :=
  sorry

/-- Definition 16.2.1 (subring ∧ submodule): the source's characterization "both a subring of `E`
and a submodule of `E`". Stated over a commutative ring `R` and a ring `A` so that the
"subring of `E`" clause has the canonical bundled owner `Subring A`. The two clauses are exactly
`∃ T : Subring A, (T : Set A) = S` and `∃ M : Submodule R A, (M : Set A) = S`. -/
theorem isSubalgebra_iff_exists_subring_and_submodule {R : Type u} {A : Type v} [CommRing R]
    [Ring A] [Algebra R A] (S : Set A) :
    IsSubalgebra R A S ↔
      (∃ T : Subring A, (T : Set A) = S) ∧ ∃ M : Submodule R A, (M : Set A) = S :=
  sorry

end Subalgebra

-- Canonical mathlib API underlying Definition 16.2.1: the bundled owner `Subalgebra R A`, the
-- projections realizing the source's "subring of `E`" and "submodule of `E`" clauses, the closure
-- construction recovering a `Subalgebra` from a submodule with `1` and multiplicative closure, the
-- round-trip bridges, and the instance viewing `S` as an `R`-algebra in its own right.
#check Subalgebra.mk
#check Subalgebra.toSubring
#check Subalgebra.toSubmodule
#check Submodule.toSubalgebra
#check Subalgebra.toSubmodule_toSubalgebra
#check Submodule.toSubalgebra_toSubmodule
#check SubalgebraClass.toAlgebra
#check Subalgebra.ofClass
#check Subalgebra.algebraMap_mem
#check Subalgebra.range_subset
#check Subalgebra.one_mem
#check Subalgebra.add_mem
#check Subalgebra.mul_mem
#check Subalgebra.smul_mem
