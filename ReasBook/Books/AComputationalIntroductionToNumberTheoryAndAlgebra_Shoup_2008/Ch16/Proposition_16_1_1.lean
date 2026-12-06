/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Algebra.ScalarMul

/-!
# Proposition 16.1.1

"A computational introduction to number theory and algebra", §16.1 (*Algebras*):

> A simple consequence of the definition is that for all `c, d ∈ R` and `α, β ∈ E`, we have
> `(c α) (d β) = (c d) (α β)`. From this, it follows that for all `c ∈ R`, `α ∈ E`, and `k ≥ 0`,
> we have `(c α)^k = c^k α^k`.

Here `c α` is the scalar product `c • α` and `α β` is the ring multiplication `α * β`, in the
source context where `R` and `E` are commutative rings and `E` is an `R`-algebra.
-/

public section

universe u v

/- Proposition 16.1.1 (1): for `c d : R` and `α β : E` in a commutative algebra `E` over a
commutative ring `R`, we have `(c • α) * (d • β) = (c * d) • (α * β)`. -/
#check (ReasLib.Algebra.smul_mul_smul_eq_smul_mul :
  ∀ {R E : Type} [CommSemiring R] [CommSemiring E] [Algebra R E]
    (c d : R) (α β : E), (c • α) * (d • β) = (c * d) • (α * β))

/- Proposition 16.1.1 (2): for `c : R`, `α : E` and `k : ℕ` in a commutative algebra `E` over a
commutative ring `R`, we have `(c • α) ^ k = c ^ k • α ^ k`. -/
#check (ReasLib.Algebra.smul_pow_eq_smul_pow :
  ∀ {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    (c : R) (α : E) (k : ℕ), (c • α) ^ k = c ^ k • α ^ k)

end
