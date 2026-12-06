/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Arithmetic progressions of integers

Shoup, *A Computational Introduction to Number Theory and Algebra*, Definition 5.8.1
(§5.5.4, "Primes in arithmetic progressions"): for a positive integer `d` and any integer `a`,
the arithmetic progression with first term `a` and common difference `d` consists of all integers
of the form `a + d * m`, `m = 0, 1, 2, …`.

This module owns that notion as a set of integers. The set-valued form is the reusable primitive
consumed later in §5.5.4 by Dirichlet's theorem and the count `π(x; d, a)`, and its residue-class
reading `x ∈ arithmeticProgression a d ↔ a ≡ x [ZMOD d]` lives in the companion module
`Ch5.Definition_5_8_1_ResidueClass`.
-/

namespace Int

@[expose] public section

/-- Definition 5.8.1: the arithmetic progression with first term `a` and common difference `d`,
the set of all integers of the form `a + d * m` for `m = 0, 1, 2, …`. It is spelled as the range of
the map `m ↦ a + d * ↑m`, so membership is witnessed by the index `m`; the source's positivity
condition `0 < d` is not needed to form the term and is carried only by results that need it (e.g.
the congruence bridge). -/
def arithmeticProgression (a : ℤ) (d : ℕ) : Set ℤ :=
  Set.range fun m : ℕ ↦ a + d * ↑m

/-- The defining unfolding of `Int.arithmeticProgression`: the progression is the range of the map
`m ↦ a + d * ↑m`, the normal form for rewriting a progression into its index representation. -/
theorem arithmeticProgression_def (a : ℤ) (d : ℕ) :
    arithmeticProgression a d = Set.range fun m : ℕ ↦ a + d * ↑m :=
  sorry

/-- Membership in an arithmetic progression: `x` lies in `Int.arithmeticProgression a d` exactly
when it is the term `a + d * m` for some index `m : ℕ`, matching the source's description of the
progression as the terms `a + d * m`, `m = 0, 1, 2, …`. -/
theorem mem_arithmeticProgression {a x : ℤ} {d : ℕ} :
    x ∈ arithmeticProgression a d ↔ ∃ m : ℕ, a + d * ↑m = x :=
  sorry

end

end Int
