/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Defs

/-!
# Definition 13.1.2: module terminology and scalar notation

Shoup calls an `R`-module `M` a module over `R`, and calls elements of `R` scalars. The
scalar multiplication map `μ : R × M → M` of Definition 13.1 is mathlib's `SMul.smul`, and
the scalar product `μ(c, α)`, written `c α` or `c · α` in the source, is the Lean expression
`c • α`. With this notation, properties (i)-(iv) of Definition 13.1 read
`c • (d • α) = (c * d) • α`, `(c + d) • α = c • α + d • α`,
`c • (α + β) = c • α + c • β`, and `(1 : R) • α = α`. These are the canonical mathlib
`Module`/`DistribMulAction` laws, restated below as atomic companions.
-/

/- Definition 13.1.2: the scalar multiplication laws (i)-(iv) are the canonical mathlib
`Module` axioms, with `μ(c, α)` rendered as `c • α`. -/

#check Module
#check Module.add_smul
#check Module.zero_smul
#check smul_add
#check mul_smul
#check one_smul

/-- Definition 13.1.2 (1): with `μ(c, α) = c • α`, the axiom `c(dα) = (cd)α` reads
`c • (d • α) = (c * d) • α`. -/
public theorem smul_smul_eq {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
    (c d : R) (α : M) : c • (d • α) = (c * d) • α := sorry

/-- Definition 13.1.2 (2): with `μ(c, α) = c • α`, the axiom `(c + d)α = cα + dα` reads
`(c + d) • α = c • α + d • α`. -/
public theorem add_smul_eq {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
    (c d : R) (α : M) : (c + d) • α = c • α + d • α := sorry

/-- Definition 13.1.2 (3): with `μ(c, α) = c • α`, the axiom `c(α + β) = cα + cβ` reads
`c • (α + β) = c • α + c • β`. -/
public theorem smul_add_eq {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
    (c : R) (α β : M) : c • (α + β) = c • α + c • β := sorry

/-- Definition 13.1.2 (4): with `μ(c, α) = c • α`, the axiom `1_R α = α` reads
`(1 : R) • α = α`. -/
public theorem one_smul_eq {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]
    (α : M) : (1 : R) • α = α := sorry
