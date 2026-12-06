/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.End

/-!
# Notation 13.1.1: unambiguous scalar products

Notation 13.1.1: In an `R`-module `M` there are two additions at play, addition in `R`
(such as `c + d`) and addition in `M` (such as `α + β`), and two multiplications,
multiplication in `R` (such as `c * d`) and scalar multiplication (such as `c • α`).
By module law (i), the scalar product `c • (d • α)` may be written unambiguously as the
reassociated product `(c * d) • α`, since both interpretations yield the same value.

The fixed-scalar map `α ↦ c • α` is the additive endomorphism `Module.toAddMonoidEnd R M c`.
-/

#check smul_smul
#check Module.toAddMonoidEnd

/-- Notation 13.1.1: by module law (i), `c • (d • α)` and `(c * d) • α` agree, so the scalar
product `cdα` is unambiguous; this is mathlib's `smul_smul`. -/
public theorem sourceScalarAssoc {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M]
    [Module R M] (c d : R) (α : M) : c • (d • α) = (c * d) • α := sorry
