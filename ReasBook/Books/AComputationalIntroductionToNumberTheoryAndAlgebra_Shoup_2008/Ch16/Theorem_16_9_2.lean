/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Minimal polynomial of an element of a finite-dimensional algebra

"A computational introduction to number theory and algebra", §16.5 (*Minimal polynomials*).
The source's Theorem 16.20 says that if `E` is a commutative `F`-algebra of finite dimension
`n` as an `F`-vector space, then every `α ∈ E` has a non-zero minimal polynomial of degree at
most `n`.

The minimal polynomial of `α` is mathlib's `minpoly F α`, and the source dimension `n` is
`Module.finrank F E`, the ordinary dimension of `E` as an `F`-vector space. The single main
labeled theorem is `Ch16.minpoly_ne_zero_and_natDegree_le_finrank`, which records both source
clauses. The atomic clauses are unlabeled companions below, and the source symbol `n` is
recovered by `minpoly_natDegree_le_of_finrank_eq`.
-/

@[expose] public section

open Polynomial

namespace Ch16

universe u v

variable {F : Type u} {E : Type v} [Field F] [CommRing E] [Algebra F E]
  [FiniteDimensional F E]

/-- Theorem 16.9.2: if `E` is a commutative `F`-algebra whose underlying `F`-vector space is
finite-dimensional, then every `α ∈ E` has a non-zero minimal polynomial `minpoly F α`
(1) whose `natDegree` is at most the dimension `Module.finrank F E` of `E` over `F` (2). -/
theorem minpoly_ne_zero_and_natDegree_le_finrank (α : E) :
    minpoly F α ≠ 0 ∧ (minpoly F α).natDegree ≤ Module.finrank F E := ⟨minpoly.ne_zero_of_finite F α, minpoly.natDegree_le α⟩

/-- The first clause of Theorem 16.20: every `α` in a finite-dimensional commutative
`F`-algebra has a non-zero minimal polynomial `minpoly F α`. -/
theorem minpoly_ne_zero_of_finiteDimensional (α : E) : minpoly F α ≠ 0 := minpoly.ne_zero_of_finite F α

/-- The second clause of Theorem 16.20: in a finite-dimensional commutative `F`-algebra, the
minimal polynomial of every `α` has `natDegree` at most `Module.finrank F E`. -/
theorem minpoly_natDegree_le_finrank (α : E) :
    (minpoly F α).natDegree ≤ Module.finrank F E := minpoly.natDegree_le α

/-- The degree bound specialized to the source's dimension symbol: if
`Module.finrank F E = n`, then `(minpoly F α).natDegree ≤ n`. -/
theorem minpoly_natDegree_le_of_finrank_eq_of_commRing (α : E) (n : ℕ)
    (hdim : Module.finrank F E = n) :
    (minpoly F α).natDegree ≤ n := by simpa only [hdim] using (minpoly.natDegree_le (A := F) α)

/-- The `Polynomial.degree` normal form of the source degree bound. -/
theorem minpoly_degree_le_finrank (α : E) :
    (minpoly F α).degree ≤ (Module.finrank F E : WithBot ℕ) := minpoly.degree_le α

end Ch16

end

-- Canonical mathlib owners of the minimal-polynomial results above.
#check @minpoly
#check @minpoly.ne_zero_of_finite
#check @minpoly.natDegree_le
#check @minpoly.degree_le
#check @FiniteDimensional
#check @Module.finrank
#check @Module.Free.of_divisionRing
