/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_6

/-!
# Proposition 21.3.5 — `σ_p` acts like the `p`-power map on all of `E`

Shoup, Section 21.2.2: the `p`-power map on `E = Z_p[X] ⧸ (X^r - 1)` is a `Z_p`-algebra
homomorphism, and for `α = g(ξ)` with `g ∈ Z_p[X]` the identity `g(ξ)^p = g(ξ^p)` (Theorem 16.7)
combined with `σ_p(ξ) = ξ^p` gives

  `α^p = g(ξ)^p = g(ξ^p) = σ_p(α)`.

Since every `α ∈ E` is `g(ξ)` for some `g`, the map `σ_p` acts just like the `p`-power map on all
elements of `E`. The polynomial-substitution step is owned by `AKSSetup.sigma_aeval` and the
global identity by `AKSSetup.sigma_p_power_map` (both in `Ch21.Remark_21_3_6`); this file records
the source-facing statement and its canonical `p`-power-action-locus form.
-/

public section

open AKSSetup

/-- Proposition 21.3.5: for every `α` in `E = Z_p[X] ⧸ (X^r - 1)`, the AKS algebra map `σ_p`
acts just like the `p`-power map, i.e. `S.sigma S.p α = α ^ S.p`. Writing `α = g(ξ)`, the
`Z_p`-algebra homomorphism property of the `p`-power map gives `α^p = g(ξ)^p`, the substitution
`g(ξ)^p = g(ξ^p)` gives `g(ξ^p) = g(σ_p ξ)`, and `S.sigma S.p` evaluates `ξ` to `ξ^p`, so
`α^p = σ_p(α)`. -/
theorem AKSSetup.sigma_p_power_map_of_polynomial (S : AKSSetup) (α : S.QuotientRing) :
    S.sigma S.p α = α ^ S.p := sorry

/-- Proposition 21.3.5, locus form: every `α ∈ E` lies in the `p`-power-action locus
`D(p) = {α : E | σ_p(α) = α^p}`. -/
theorem AKSSetup.mem_locus_sigma_p (S : AKSSetup) (α : S.QuotientRing) :
    α ∈ PowAction.locus (S.sigma S.p).toRingHom S.p := sorry

end
