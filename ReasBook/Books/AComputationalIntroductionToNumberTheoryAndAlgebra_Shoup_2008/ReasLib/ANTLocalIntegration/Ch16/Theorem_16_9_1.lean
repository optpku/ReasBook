/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Theorem 16.9.1

"A computational introduction to number theory and algebra", §16.5 (*Minimal polynomials*):

> **Theorem 16.20.** Suppose `E` is an `F`-algebra, and that as an `F`-vector space, `E` has
> finite dimension `n`. Then every `α ∈ E` has a non-zero minimal polynomial of degree at
> most `n`.

The source's minimal polynomial `φ` of `α` over `F` is mathlib's `minpoly F α`, and the
dimension `n` is `Module.finrank F E`. The non-vanishing clause and the degree bound are
recorded atomically as `(1)` and `(2)` (canonical `minpoly.ne_zero_of_finite` and
`minpoly.degree_le`). The label-free companions `minpoly_degree_le_of_finrank_eq`,
`minpoly_natDegree_le_of_finrank` and `minpoly_exists_natDegree_le_of_finrank_eq`
specialize the degree bound to the source's dimension symbol `n` and recover the
vanishing polynomial of bounded degree used in the source proof. The proof's linearly
dependent family `1, α, …, α^n` is not a public clause; its content is the existence
statement `minpoly_exists_natDegree_le_of_finrank_eq`.
-/

@[expose] public section

namespace Ch16

open Polynomial

variable {F : Type u} {E : Type v} [Field F] [Ring E] [Algebra F E] [FiniteDimensional F E]

/-- **Theorem 16.9.1 (1)**: suppose `E` is an `F`-algebra and that, as an `F`-vector space, `E`
has finite dimension `n`. Then every `α ∈ E` has a non-zero minimal polynomial
`minpoly F α`. -/
theorem minpoly_ne_zero_of_finrank (α : E) : minpoly F α ≠ 0 := minpoly.ne_zero_of_finite F α

/-- **Theorem 16.9.1 (2)**: suppose `E` is an `F`-algebra and that, as an `F`-vector space, `E`
has finite dimension `n`. Then every `α ∈ E` has minimal polynomial `minpoly F α` of degree at
most `n`. -/
theorem minpoly_natDegree_le_of_finrank_eq (α : E) (n : ℕ)
    (hdim : Module.finrank F E = n) :
    (minpoly F α).natDegree ≤ n := by simpa only [hdim] using minpoly.natDegree_le (A := F) α

/-- The `WithBot ℕ` degree view of `Theorem 16.9.1 (2)` specialized to the source's dimension
symbol: if `Module.finrank F E = n`, then `(minpoly F α).degree ≤ (n : WithBot ℕ)`. -/
theorem minpoly_degree_le_of_finrank_eq (α : E) (n : ℕ)
    (hdim : Module.finrank F E = n) :
    (minpoly F α).degree ≤ (n : WithBot ℕ) := by simpa only [hdim] using minpoly.degree_le (A := F) α

/-- The degree bound in the dimension-free form
`(minpoly F α).natDegree ≤ Module.finrank F E`, without an auxiliary dimension symbol. -/
theorem minpoly_natDegree_le_of_finrank (α : E) :
    (minpoly F α).natDegree ≤ Module.finrank F E := minpoly.natDegree_le α

/-- The source's vanishing polynomial: if `Module.finrank F E = n`, then every `α ∈ E` admits
a non-zero polynomial `p` with `aeval α p = 0` and `p.natDegree ≤ n`. -/
theorem minpoly_exists_natDegree_le_of_finrank_eq (α : E) (n : ℕ)
    (hdim : Module.finrank F E = n) :
    ∃ p : F[X], p ≠ 0 ∧ aeval α p = 0 ∧ p.natDegree ≤ n := ⟨minpoly F α, minpoly.ne_zero_of_finite F α, minpoly.aeval F α,
      minpoly_natDegree_le_of_finrank_eq α n hdim⟩

end Ch16

end

-- Canonical mathlib owners supporting the minimal-polynomial statements above.
#check @minpoly.ne_zero_of_finite
#check @minpoly.natDegree_le
#check @minpoly.degree_le
#check @Module.finrank
#check @IsAlgebraic.of_finite
