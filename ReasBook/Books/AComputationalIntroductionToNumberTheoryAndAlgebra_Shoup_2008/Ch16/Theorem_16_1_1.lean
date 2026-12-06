/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Defs

/-!
# Theorem 16.1.1

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

> If `E` is an `R`-algebra, then the map `τ : R → E`, `c ↦ c · 1_E` is a ring homomorphism, and
> `c α = τ(c) α` for all `c ∈ R` and `α ∈ E`.

The map `τ` is the canonical mathlib owner `algebraMap R E : R →+* E`, whose existence as a bundled
ring homomorphism *is* the first clause, and whose defining scalar-multiplication law
`r • x = algebraMap R E r * x` is the second clause.
-/

public section

universe u v

variable {R : Type u} {E : Type v} [CommSemiring R] [Semiring E] [Algebra R E]

/- Theorem 16.1.1: for an `R`-algebra `E`, the map `τ : R → E`, `c ↦ c • (1 : E)`, is a ring
homomorphism, namely the bundled structure map `algebraMap R E : R →+* E`, and for all `c : R` and
`α : E` one has `c • α = algebraMap R E c * α`. -/
#check (algebraMap R E : R →+* E)
#check (Algebra.algebraMap_eq_smul_one (R := R) (A := E) : ∀ c : R, algebraMap R E c = c • 1)
#check (Algebra.smul_def (R := R) (A := E) : ∀ (c : R) (α : E), c • α = algebraMap R E c * α)

end
