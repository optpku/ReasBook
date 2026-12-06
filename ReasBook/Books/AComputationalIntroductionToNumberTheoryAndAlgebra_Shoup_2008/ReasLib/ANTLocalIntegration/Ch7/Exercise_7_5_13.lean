/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Lattice
public import Mathlib.LinearAlgebra.Span.Defs


/-!
# Exercise 7.5.13: an increasing union of ideals is an ideal

Shoup, §7.3 Ideals and quotient rings (source numbering Exercise 7.37): given a ring `R` and a
sequence of ideals `I i ⊆ I (i + 1)` (`I : ℕ →o Ideal R`), the union
`⋃_{i = 0}^{∞} I i` is again an ideal of `R`.

Mathlib owns this mathematics: `Ideal R` is a complete lattice, the union is the supremum
`⨆ i, I i`, and for a monotone `ℕ`-indexed family the set-theoretic union agrees with it
(`Submodule.coe_iSup_of_chain`). The declarations below are therefore thin source-facing
specializations of the canonical `⨆` owner; the source's objects and quantifiers are preserved.
-/

public section

universe u

namespace Ch7

/-- **Exercise 7.5.13** (source Exercise 7.37). Let `R` be a commutative ring and let
`I : ℕ →o Ideal R` be a nondecreasing sequence of ideals, `I i ≤ I (i + 1)` for all `i`. Then the
union `⋃_{i = 0}^{∞} I i` is the supremum `⨆ i, I i` of the sequence in the complete lattice
`Ideal R`, and hence the set-theoretic union `⋃ i, (I i : Set R)` is again an ideal of `R`. -/
theorem exercise_7_5_13_monotone_iSup (R : Type u) [CommRing R] (I : ℕ →o Ideal R) :
    (⨆ i, I i : Set R) = ⋃ i, (I i : Set R) :=
  sorry

/-- **Exercise 7.5.13** (membership form). For a nondecreasing sequence of ideals
`I : ℕ →o Ideal R`, an element `x : R` lies in the union `⨆ i, I i` exactly when it lies in one
of the `I i`. -/
theorem exercise_7_5_13_mem_iSup_iff (R : Type u) [CommRing R] (I : ℕ →o Ideal R)
    (x : R) : x ∈ (⨆ i, I i) ↔ ∃ i, x ∈ I i :=
  sorry

end Ch7

end
