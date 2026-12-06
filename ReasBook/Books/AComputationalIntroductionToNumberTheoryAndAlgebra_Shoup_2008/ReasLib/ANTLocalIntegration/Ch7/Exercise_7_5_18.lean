/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Exercise 7.5.18: a maximal-ideal square argument

Shoup, §7.3 Ideals and quotient rings (Exercise 7.43 within the source, carried under this
item's label `Exercise 7.5.18`): if `M` is a maximal ideal of a commutative ring `R`, and
`a * b ∈ M * M` while `b ∉ M`, then `a ∈ M * M`, where the ring-theoretic product `M ^ 2`
is written as the ideal product `M * M`.

The statement is phrased over mathlib's canonical owners `Ideal`, `Ideal.IsMaximal`, and the
multiplication instance on `Ideal R`; no new data or wrapper structure is introduced.
-/

public section

universe u

namespace Ch7

/-- **Exercise 7.5.18**. Let `M` be a maximal ideal of a commutative ring `R`, and let
`a b : R`. If `a * b ∈ M * M` and `b ∉ M`, then `a ∈ M * M`, where `M ^ 2` is the
ring-theoretic product `M * M`. -/
theorem exercise_7_5_18_mul_mem_sq_of_mem_mul_sq {R : Type u} [CommRing R]
    (M : Ideal R) (hM : M.IsMaximal) (a b : R) (h : a * b ∈ M * M) (hb : b ∉ M) :
    a ∈ M * M :=
  sorry

end Ch7

end
