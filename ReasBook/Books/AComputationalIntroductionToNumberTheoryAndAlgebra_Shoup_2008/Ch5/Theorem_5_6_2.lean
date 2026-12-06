/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.EulerProduct

/-!
# Theorem 5.6.2: the Euler product for the Riemann zeta function

Source (Shoup, §5.5.2, eq. (5.13)): for every real number `s > 1`,
ζ(s) = ∏_p (1 - p^{-s})^{-1}, the product being over all primes `p`. As the source records, the
right-hand side is interpreted as the limit of the finite products over the primes `p < n`.

The reusable mathematical owner of this statement is `ReasLib.NumberTheory.EulerProduct`; this
file is a thin source-facing bridge. The textbook's ζ is `riemannZeta : ℂ → ℂ`, and its `p^{-s}`
is the complex power `(p : ℂ) ^ (-(s : ℂ))`.
-/

@[expose] public section

open Filter Nat Topology EulerProduct

namespace EulerProduct

/- Theorem 5.6.2 (eq. (5.13)): for every real number `s > 1`,
ζ(s) = ∏_p (1 - p^{-s})⁻¹, the product over all primes `p`, read as the limit of the finite
products over the primes `p < n`. -/
#check (EulerProduct.riemannZeta_eulerProduct_real : ∀ s : ℝ, 1 < s → Tendsto (fun n : ℕ ↦ ∏ p ∈ primesBelow n, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹) atTop (𝓝 (riemannZeta (s : ℂ))))

end EulerProduct
