/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
# The Euler product for the Riemann zeta function at real parameters

For a real number `s > 1`, the Riemann zeta function satisfies

`ζ(s) = ∏_p (1 - p^{-s})^{-1}`,

the product being taken over all primes `p`. The product is realised in the usual three
equivalent ways: as the limit of the finite products over the primes `p < n`, as a
multiplicative `HasProd` statement for the family indexed by the type `Primes`, and as an
infinite product `∏'`.

Here `ζ` is `riemannZeta : ℂ → ℂ` evaluated at the coercion of `s`, and the factor
`p^{-s}` is the complex power `(p : ℂ) ^ (-(s : ℂ))`.
-/

@[expose] public section

open Filter Nat Topology EulerProduct

namespace EulerProduct

/-- For every real number `s > 1`, the Riemann zeta function `ζ(s)` is the limit, as `n → ∞`, of
the finite products `∏_{p < n} (1 - p^{-s})^{-1}` taken over the primes `p`. -/
theorem riemannZeta_eulerProduct_real (s : ℝ) (hs : 1 < s) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ primesBelow n, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) atTop
      (𝓝 (riemannZeta (s : ℂ))) :=
  by
    apply riemannZeta_eulerProduct
    simpa using hs

/-- For a real number `s > 1`, the family `p ↦ (1 - p^{-s})^{-1}` indexed by the primes has
product `ζ(s)`. -/
theorem riemannZeta_eulerProduct_real_hasProd (s : ℝ) (hs : 1 < s) :
    HasProd (fun p : Primes ↦ (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) (riemannZeta (s : ℂ)) :=
  sorry

/-- For a real number `s > 1`, the infinite product `∏'_p (1 - p^{-s})^{-1}` over all primes
equals `ζ(s)`. -/
theorem riemannZeta_eulerProduct_real_tprod (s : ℝ) (hs : 1 < s) :
    ∏' p : Primes, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹ = riemannZeta (s : ℂ) :=
  sorry

end EulerProduct
