/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Remark 13.4.1: the empty family

Shoup, §13.4 "Linear independence and bases", **Remark 13.4.1**: "The family
`{α_i}_{i = 1}^n` may also be empty (i.e., `n = 0`), in which case it is linearly independent,
and spans the submodule `{0_M}`."

The empty family is formalized as a family `v : Fin 0 → M`. Its independence is mathlib's
`LinearIndependent R v`, and its span `Submodule.span R (Set.range v)` is characterized by the
canonical zero submodule `⊥`, with the source's set `{0_M}` recovered pointwise by
`x = 0`. The ambient `[Semiring R] [AddCommMonoid M] [Module R M]` matches the surrounding item
`Definition 13.4.1` and specializes to the source's ring-module setting. The two conclusions of
the remark are independent clauses and are stated separately.
-/

public section

universe u v

variable {R : Type u} {M : Type v}
variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- Remark 13.4.1 (1): the empty family `v : Fin 0 → M` is linearly independent over `R`. -/
theorem Submodule.linearIndependent_fin_zero (v : Fin 0 → M) : LinearIndependent R v := sorry

/-- Remark 13.4.1 (2): the empty family `v : Fin 0 → M` spans the zero submodule. -/
theorem Submodule.span_fin_zero_eq_bot (v : Fin 0 → M) :
    Submodule.span R (Set.range v) = ⊥ := sorry

/-- Remark 13.4.1 (2), pointwise form: the submodule spanned by the empty family `v : Fin 0 → M`
consists exactly of the zero of `M`, i.e. of the source's `{0_M}`. -/
theorem Submodule.mem_span_fin_zero_iff (v : Fin 0 → M) (x : M) :
    x ∈ Submodule.span R (Set.range v) ↔ x = 0 := sorry
