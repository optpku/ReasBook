/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import Mathlib.Algebra.IsPrimePow

/-!
# Exercise 8.7.1: the modulo-linear hash family is pairwise independent

For each positive integer `n`, let `I_n = {0, …, n - 1}` (spelled `Fin n`). Let `m` be a power of a
prime, `ℓ` a positive integer, `S = I_m^{×ℓ}` and `R = I_{m²}^{×(ℓ+1)}`, and for `r ∈ R` let
`Φ_r : S → I_m` be the hash function sending `(s_1, …, s_ℓ)` to
`⌊((r_0 + r_1 s_1 + ⋯ + r_ℓ s_ℓ) mod m²) / m⌋`.

The construction `Φ_r` is `HashFamily.phi`, and the statement that the family `{Φ_r}_{r ∈ R}` is
pairwise independent from `S` to `I_m` is `HashFamily.IsPairwiseIndependent (HashFamily.phi m ℓ)`.
-/

public section

namespace HashFamily

/-- Exercise 8.7.1 (book number Exercise 8.47): let `m` be a power of a prime and `ℓ` a positive
integer. Then the family `{Φ_r}_{r ∈ I_{m²}^{×(ℓ+1)}}` of hash functions
`Φ_r(s) = ⌊((r_0 + r_1 s_1 + ⋯ + r_ℓ s_ℓ) mod m²) / m⌋` from `S = I_m^{×ℓ}` to `I_m` is pairwise
independent. -/
theorem phi_isPairwiseIndependent (m ℓ : ℕ) [NeZero m] (hm : IsPrimePow m) (hℓ : 0 < ℓ) :
    IsPairwiseIndependent (phi m ℓ) :=
  sorry

end HashFamily
