/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Theorem 7.5.2: sums and intersections of ideals

Shoup, §7.3 Ideals and quotient rings, Theorem 7.18: if `I₁` and `I₂` are ideals of a commutative
ring `R`, then `I₁ + I₂` and `I₁ ⊓ I₂` (the set intersection) are ideals of `R`.

The reusable owner is mathlib's bundled `Ideal R` together with its lattice operations: the sum is
`I₁ ⊔ I₂` and the set intersection is `I₁ ⊓ I₂`, both already terms of `Ideal R`. The source's
two clauses are therefore recorded as labeled canonical checks: `Ideal.add_eq_sup` identifies
`I₁ + I₂` with `I₁ ⊔ I₂`, while both operations are confirmed to be ideals by their type
annotation `Ideal R`. The set-theoretic readings are `Submodule.mem_sup` for the sum and the
definitional infimum membership for the intersection.
-/

public section

universe u

variable {R : Type u} [CommRing R] {I₁ I₂ : Ideal R}

/- Theorem 7.5.2: sum and intersection of ideals

For a commutative ring `R` and ideals `I₁`, `I₂` of `R`:

(1) The sum `I₁ + I₂` is an ideal of `R`, namely `I₁ ⊔ I₂`, and its elements are exactly the
sums `a + b` with `a ∈ I₁` and `b ∈ I₂`.

(2) The set intersection `I₁ ∩ I₂` is an ideal of `R`, namely `I₁ ⊓ I₂`, whose elements are
the elements lying in both `I₁` and `I₂`. -/
#check (Ideal.add_eq_sup (I := I₁) (J := I₂) : I₁ + I₂ = I₁ ⊔ I₂)
#check (fun (x : R) ↦ (Submodule.mem_sup (p := I₁) (p' := I₂) (x := x) :
  x ∈ I₁ ⊔ I₂ ↔ ∃ a ∈ I₁, ∃ b ∈ I₂, a + b = x))
#check (((I₁ ⊓ I₂ : Ideal R).carrier : Set R) = ((I₁ : Set R) ∩ (I₂ : Set R)))
#check (fun (x : R) ↦ (Iff.rfl : (x ∈ I₁ ⊓ I₂) ↔ (x ∈ I₁ ∧ x ∈ I₂)))

end
