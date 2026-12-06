/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Exercise 16.11.1

"A computational introduction to number theory and algebra", §16.7 (*Formal derivatives*):

> Show that for `g₁, …, gₙ ∈ R[X]`, we have
> `D(∏ᵢ gᵢ) = ∑ᵢ D(gᵢ) ∏_{j ≠ i} gⱼ`
> and that for `g ∈ R[X]` and `n ≥ 1`, we have `D(gⁿ) = n g^{n-1} D(g)`.

The source's formal derivative `D` is mathlib's `Polynomial.derivative`. The finite list
`g₁, …, gₙ` is encoded as a function `f : ι → R[X]` on a finite index set `s : Finset ι`, and the
product `∏_{j ≠ i} gⱼ` is the `Finset` product over `s.erase i`. The factor order on the right
hand side is the source's `D(gᵢ) · ∏_{j ≠ i} gⱼ` (mathlib's `derivative_prod_finset` records the
commuted order, which agrees since `R` is commutative). The power rule is stated in the `n + 1`
presentation so that the source's hypothesis `n ≥ 1` appears without a normalization of `n - 1`.
-/

@[expose] public section

open Finset

namespace Polynomial

/-- Exercise 16.11.1 (1): for polynomials `g₁, …, gₙ ∈ R[X]` indexed by a finite set `s`, the
formal derivative satisfies the product rule `D(∏ᵢ gᵢ) = ∑ᵢ D(gᵢ) ∏_{j ≠ i} gⱼ`. -/
theorem derivative_prod_finset_eq_sum {R : Type u} [CommRing R] {ι : Type v} [DecidableEq ι]
    {s : Finset ι} {f : ι → R[X]} :
    derivative (∏ i ∈ s, f i) = ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := sorry

/-- Exercise 16.11.1 (2): for `g ∈ R[X]` and `n ≥ 1`, written as `n = m + 1`, the formal
derivative satisfies `D(gⁿ) = n g^{n-1} D(g)`. -/
theorem derivative_pow_succ_eq_mul_pow_mul_derivative {R : Type u} [CommRing R] (g : R[X])
    (m : ℕ) :
    derivative (g ^ (m + 1)) = C ((m + 1 : ℕ) : R) * g ^ m * derivative g := sorry

end Polynomial
