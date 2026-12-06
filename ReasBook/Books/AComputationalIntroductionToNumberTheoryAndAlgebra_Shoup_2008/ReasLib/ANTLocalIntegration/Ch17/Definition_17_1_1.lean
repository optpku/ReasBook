/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen

open Polynomial

/-!
# Shoup, Chapter 17, Section 17.1: Definition 17.1.1

Definition 17.1.1. For `g ∈ R[X]`, the length `len(g)` is the length of its coefficient vector;
more precisely, `len(g) = deg(g) + 1` if `g ≠ 0`, and `len(0) = 1`.

This notion is owned by `PolyQuotient.polyLen`, a `ℕ`-valued function on `R[X]` over any semiring
`R` with decidable equality. Its two source clauses are the companions `PolyQuotient.polyLen_zero`
(`len(0) = 1`) and `PolyQuotient.polyLen_eq_natDegree_add_one` (`len(g) = deg(g) + 1` for `g ≠ 0`),
and `PolyQuotient.polyLen_eq_coeffList_length` records that for `g ≠ 0` it is the length of the
coefficient list `Polynomial.coeffList g`. The uniformity with `coeffList` at zero is exposed by
`PolyQuotient.polyLen_eq_coeffList_length_add_one`.
-/

public section

namespace PolyQuotient

universe u

variable {R : Type u} [Semiring R] [DecidableEq R]

-- Definition 17.1.1: the polynomial length `len`, the length of the coefficient vector of
-- `g ∈ R[X]`.
#check PolyQuotient.polyLen

/-- Uniform coefficient-vector presentation of `len`: for every `g ∈ R[X]`,
`len(g) = (coeffList g).length + 1` when `g = 0` and `len(g) = (coeffList g).length` otherwise,
so `len` is the coefficient-vector length with the zero polynomial's empty list adjusted to `1`. -/
theorem polyLen_eq_coeffList_length_add_one (g : R[X]) :
    polyLen g = g.coeffList.length + if g = 0 then 1 else 0 :=
  sorry

end PolyQuotient

end
