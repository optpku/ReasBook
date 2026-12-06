/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Example 13.4.3: the monomial basis of polynomials of degree less than `ℓ`

For a commutative semiring `R` and `ℓ : ℕ`, the mathlib submodule
`Polynomial.degreeLT R ℓ` of `R[X]` consists of the polynomials of degree less than
`ℓ`. The canonical basis `Polynomial.degreeLT.basis R ℓ` is indexed by `Fin ℓ`, and its
`i`-th vector is `X ^ i`, so index `i` corresponds to the source vector `X ^ (i - 1)`
in the family indexed by `i = 1, …, ℓ`. The coefficient coordinates are recorded by
`Polynomial.degreeLT.basis_repr`.
-/

@[expose] public section

/-
Example 13.4.3: for `R` a ring (here any `Semiring R`) and `ℓ ≥ 0`, the source family
`{X ^ (i - 1)}_{i = 1}^{ℓ}` is a basis of `R[X]_{<ℓ}` over `R`. In Lean, the submodule
`Polynomial.degreeLT R ℓ` is the canonical owner of `R[X]_{<ℓ}`, and the family is
exactly the canonical bundled basis `Polynomial.degreeLT.basis R ℓ : Module.Basis (Fin ℓ)
R (Polynomial.degreeLT R ℓ)`: the index `i : Fin ℓ` corresponds to the source position
`i + 1` with vector `X ^ i`, as recorded by `Polynomial.degreeLT.basis_val`, and the
coordinates are the coefficient function of `Polynomial.degreeLT.basis_repr`. The owner
requires only `[Semiring R]`, which covers the source's commutative-ring case.
-/

#check @Polynomial.degreeLT
#check @Polynomial.mem_degreeLT
#check @Polynomial.degreeLT.basis
#check @Polynomial.degreeLT.basis_val
#check @Polynomial.degreeLT.basis_repr
