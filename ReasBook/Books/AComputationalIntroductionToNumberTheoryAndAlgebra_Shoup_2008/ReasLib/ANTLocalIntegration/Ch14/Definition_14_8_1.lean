/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definition 14.8.1: the row rank of a matrix

The source defines the *row rank* of a matrix `A` over a field `F` to be the dimension of its
row space, which is equal to `dim_F (Im λ_A)`. Here `λ_A : F^{1×m} ⟶ F^{1×n}` is
right-multiplication by `A`, `v ↦ vA`.

Mathlib owns every constituent notion, so this item is recorded as a canonical reuse block:

* `λ_A` is `Matrix.vecMulLinear A : (m → F) →ₗ[F] (n → F)`, whose action is `v ᵥ* A`;
* the row space is the range of `λ_A`, and `range_vecMulLinear` identifies it with the span of the
  rows `Set.range A.row`;
* the row rank is `Matrix.rank A`, and `Matrix.rank_eq_finrank_span_row` states it as the dimension
  of that span.

The thin source-facing bridge `rowRank_eq_finrank_range` restates the definitional identity
`row rank = dim_F (Im λ_A)` in the source's own terms.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

-- Definition 14.8.1 (canonical owners): the map `λ_A` of right-multiplication by `A`, its range
-- (the row space), the row rank, and the canonical row-rank identities are all already mathlib API.
-- `Matrix.vecMulLinear A` is the source map `λ_A : v ↦ vA`;
-- `range_vecMulLinear A` identifies the row space `Im λ_A` with the span of the rows `A.row`;
-- `Matrix.rank A` is the row rank, and `Matrix.rank_eq_finrank_span_row A` computes it as the
-- dimension of that row span.
#check @Matrix.vecMulLinear
#check @range_vecMulLinear
#check @Matrix.rank
#check @Matrix.rank_eq_finrank_span_row
#check @Module.finrank

/-- Definition 14.8.1: the row rank of `A` is the dimension of its row space, equal to
`dim_F (Im λ_A)`. Here `λ_A` is right-multiplication by `A`, i.e. `Matrix.vecMulLinear A`, and the
value is the canonical `Matrix.rank A`. -/
theorem rowRank_eq_finrank_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Matrix.rank A = Module.finrank F (LinearMap.range A.vecMulLinear) := sorry

end Ch14
