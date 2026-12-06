/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_2_1

/-!
# Theorem 16.2.1: when a subring of an `R`-algebra is a subalgebra

Let `E` be an `R`-algebra and let `T` be a subring of `E`. Then `T` is a subalgebra of `E`
(over `R`) if and only if `T` contains every scalar multiple `c • 1_E` of `1_E`, equivalently
`algebraMap R E c`, for all `c ∈ R`. When `E` is an `R`-algebra via the inclusion `R ⊆ E`, this
specializes to: `T` is a subalgebra if and only if `T` contains `R`.

Mathlib packages the "`T` is a subalgebra" side as the existence of a bundled owner
`Subalgebra R A` with underlying set `(T : Set A)`, and the "`T` is a subring" side as the
explicit concrete datum `T : Subring A`. By `Algebra.algebraMap_eq_smul_one`,
`algebraMap R A c = c • (1 : A)`, so `T` contains `R` — in the inclusion presentation, where
`(R : Set A)` is `Set.range (algebraMap R A)` — exactly when `T` contains every `c • 1_E`.
-/

public section

namespace Subalgebra

/-- Theorem 16.2.1 (quoted source label: Theorem 16.4): let `E` be an `R`-algebra and let `T` be a
subring of `E`. Then `T` is a subalgebra of `E` over `R` if and only if `T` contains
`c • 1_E = algebraMap R E c` for all `c ∈ R`. The inclusion case, where `E` is an `R`-algebra
through `R ⊆ E`, is exactly the statement that `T` contains `R`, recorded here as
`Set.range (algebraMap R A) ⊆ (T : Set A)`.

"`T` is a subalgebra" is expressed as the existence of a bundled `Subalgebra R A` whose underlying
set is `(T : Set A)`; the carrier `T` itself remains the explicit concrete datum. -/
theorem subring_isSubalgebra_iff {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (T : Subring A) :
    (∃ S : Subalgebra R A, (S : Set A) = (T : Set A)) ↔
      Set.range (algebraMap R A) ⊆ (T : Set A) :=
  sorry

/-- Source-vocabulary bridge for Theorem 16.2.1: for the same subring `T`, containing `c • 1_A`
is containing `algebraMap R A c`, by `Algebra.algebraMap_eq_smul_one`. -/
theorem smul_one_mem_iff_algebraMap_mem {R : Type u} {A : Type v} [CommRing R]
    [Ring A] [Algebra R A] (T : Subring A) (c : R) :
    c • (1 : A) ∈ (T : Set A) ↔ algebraMap R A c ∈ (T : Set A) :=
  sorry

/-- The `c • 1_A` form of Theorem 16.2.1: a bundled `Subalgebra S` contains every scalar multiple
`c • 1_A` exactly when it contains the bottom subalgebra, i.e. exactly when
`Set.range (algebraMap R A) ⊆ (S : Set A)`. -/
theorem smul_one_mem_all_iff_bot_le {R : Type u} {A : Type v} [CommSemiring R]
    [Semiring A] [Algebra R A] (S : Subalgebra R A) :
    (∀ c : R, c • (1 : A) ∈ (S : Set A)) ↔ (⊥ : Subalgebra R A) ≤ S :=
  sorry

end Subalgebra

-- Canonical mathlib API underlying Theorem 16.2.1: the subring projection of a subalgebra, its
-- scalar-membership condition, the forward direction of the criterion, and the identification of
-- the scalar range with the bottom subalgebra.
#check Subalgebra.toSubring
#check Subalgebra.mem_toSubring
#check Subalgebra.coe_toSubring
#check Subalgebra.algebraMap_mem
#check Subalgebra.range_le
#check Subalgebra.range_subset

#check Algebra.algebraMap_eq_smul_one
open Algebra in
#check Algebra.mem_bot
#check Algebra.coe_bot
