/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Notation 16.1.1

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 439.




The prose notation `cα` for `μ(c, α)` is the canonical scalar product `c • α`; ring multiplication
`αβ` is written `α * β`. Each identity in the passage is an existing mathlib law under the
`Algebra R E` typeclass (`Algebra.smul_mul_assoc`, `Algebra.mul_smul_comm`, `smul_mul_smul`,
`smul_pow`), so this file gives atomic source-faithful restatements of the equalities quoted in
the passage, together with the underlying canonical owners in the `#check` block.

The consequence `(cα)(dβ) = (cd)(αβ)` and its iterated form `(cα)^k = c^k α^k` are recorded as
separate theorems.
-/

public section

universe u v

variable {R : Type u} {E : Type v}

/-- Notation 16.1.1 (1): left/right compatibility of the algebra action with ring
multiplication: `(c α) β = c (α β)` for `c ∈ R` and `α, β ∈ E`. -/
theorem smul_mul_eq_smul_mul [CommRing R] [Ring E] [Algebra R E] (c : R) (α β : E) :
    c • α * β = c • (α * β) := sorry

/-- Notation 16.1.1 (2): in a commutative algebra the second equality of part (iii) follows from
the first: `α (c β) = c (α β)` for `c ∈ R` and `α, β ∈ E`. -/
theorem mul_smul_eq_smul_mul [CommRing R] [CommRing E] [Algebra R E] (c : R) (α β : E) :
    α * (c • β) = c • (α * β) := sorry

/-- Notation 16.1.1 (3): transport form of part (iii) without the middle term, at the weak
semiring layer: `c α * β = α * (c β)`. -/
theorem smul_mul_eq_mul_smul [CommSemiring R] [CommSemiring E] [Algebra R E]
    (c : R) (α β : E) : c • α * β = α * (c • β) := sorry

/-- Notation 16.1.1 (4): consequence `(c α) (d β) = (c d) (α β)` for `c, d ∈ R` and
`α, β ∈ E`. -/
theorem smul_mul_smul_eq [CommRing R] [Ring E] [Algebra R E] (c d : R) (α β : E) :
    (c • α) * (d • β) = (c * d) • (α * β) := sorry

/-- Notation 16.1.1 (5): the iterated consequence `(c α)^k = c^k • α^k` for `c ∈ R`,
`α ∈ E` and `k ≥ 0`. -/
theorem smul_pow_eq [CommRing R] [Ring E] [Algebra R E] (c : R) (α : E) (k : ℕ) :
    (c • α) ^ k = c ^ k • α ^ k := sorry

end

namespace Algebra

/-- Auxiliary transport companion for the right-hand form of part (iii) in the algebra namespace,
`c • x * y = x * (c • y)`, stated over semirings. -/
public theorem smul_mul_eq_mul_smul [CommSemiring R] [Semiring A] [Algebra R A] (c : R) (x y : A) :
    c • x * y = x * (c • y) := sorry

end Algebra

#check @Algebra.smul_def
#check @Algebra.smul_mul_assoc
#check @Algebra.mul_smul_comm
#check @mul_smul_comm
#check @smul_mul_smul
#check @smul_pow
#check @Algebra.commutes
#check @Algebra.to_smulCommClass

#check @mul_smul_eq_smul_mul
#check @smul_mul_eq_mul_smul
#check @smul_mul_smul_eq
#check @smul_pow_eq
#check @Algebra.smul_mul_eq_mul_smul
