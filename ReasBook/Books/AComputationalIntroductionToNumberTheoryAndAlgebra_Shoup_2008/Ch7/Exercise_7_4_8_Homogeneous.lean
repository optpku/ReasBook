/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The homogeneous submodules `H_m` of a multivariate polynomial ring

For a commutative semiring `R` and an index type `σ`, the source's `H_m` is the `R`-span of the
monomials of total degree `m`; it is mathlib's `MvPolynomial.homogeneousSubmodule σ R m`. This
module records the source-facing companion API for that owner: membership, the zero element, the
constant-polynomial description of `H₀`, and closure under addition and products.
-/

public section

universe u v

namespace MvPolynomial

variable {σ : Type u} {R : Type v}

/-- The visible canonical fact `0 ∈ H_m` for the homogeneous submodule of degree `m`. -/
@[simp]
theorem zero_mem_homogeneousSubmodule [CommSemiring R] (m : ℕ) :
    (0 : MvPolynomial σ R) ∈ homogeneousSubmodule σ R m :=
  Submodule.zero_mem _

/-- Membership in the homogeneous part `H_m` is homogeneity of degree `m`; this is the
source-facing reading of `H_m` as the span of the total-degree-`m` monomials. -/
theorem homogeneousSubmodule_mem_iff [CommSemiring R] {m : ℕ} (p : MvPolynomial σ R) :
    p ∈ homogeneousSubmodule σ R m ↔ p.IsHomogeneous m :=
  mem_homogeneousSubmodule m p

/-- `H₀ = R` in the multivariate setting: the degree-zero part is the line spanned by `1`, i.e.
the constant polynomials. Not to be confused with `⊤`, since positive-degree monomials have
positive total degree. -/
theorem homogeneousSubmodule_degree_zero_eq_one [CommSemiring R] :
    homogeneousSubmodule σ R 0 = (1 : Submodule R (MvPolynomial σ R)) :=
  homogeneousSubmodule_zero σ

/-- `H_m` is closed under addition. -/
theorem homogeneousSubmodule_add_mem [CommSemiring R] {m : ℕ} {g h : MvPolynomial σ R}
    (hg : g ∈ homogeneousSubmodule σ R m) (hh : h ∈ homogeneousSubmodule σ R m) :
    g + h ∈ homogeneousSubmodule σ R m :=
  Submodule.add_mem _ hg hh

/-- `H_ℓ * H_m ⊆ H_{ℓ + m}`: the product of a degree-`ℓ` and a degree-`m` homogeneous polynomial is
homogeneous of degree `ℓ + m`. -/
theorem homogeneousSubmodule_mul_mem [CommSemiring R] {ℓ m : ℕ} {g h : MvPolynomial σ R}
    (hg : g ∈ homogeneousSubmodule σ R ℓ) (hh : h ∈ homogeneousSubmodule σ R m) :
    g * h ∈ homogeneousSubmodule σ R (ℓ + m) :=
  homogeneousSubmodule_mul ℓ m (Submodule.mul_mem_mul hg hh)

end MvPolynomial
