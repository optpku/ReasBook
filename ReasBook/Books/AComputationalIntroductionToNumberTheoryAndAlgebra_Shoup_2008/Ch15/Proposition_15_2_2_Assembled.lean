/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_2_Relations

/-!
# Assembled relation data for the Stage-1 relations of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. Given a `k + 1`-member family of Stage-1
relations (15.2) and integer coefficients `c`, the assembled data are
`r := ∑ᵢ cᵢ rᵢ`, `s := ∑ᵢ cᵢ sᵢ`, `δ := ∏ᵢ δᵢ^{cᵢ}`, and `eⱼ := ∑ᵢ cᵢ eᵢⱼ`. This module owns
that reusable combination API; the labeled Proposition 15.2.2 lives in
`Ch15/Proposition_15_2_2.lean`.
-/

open Finset

public section

namespace Ch15

variable {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
  {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}

/-- The combined exponent vector `(e₁, …, e_k) := c₁ v₁ + ⋯ + c_{k+1} v_{k+1}` of a Stage-1
relation family `R`; coordinate `j` is `∑ i, c i * (R i).exp j`. The source restricts `cᵢ` to
`{0, …, q - 1}` because these are the Gaussian-elimination coefficients; the linear combination
is defined for arbitrary integer coefficients. -/
@[expose]
def sedlCombinedExponent (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) : Fin P.k → ℤ :=
  fun j ↦ ∑ i, c i * (R i).exp j

/-- Coordinate `j` of the combined exponent vector is `∑ i, c i * (R i).exp j`. -/
theorem sedlCombinedExponent_apply (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) (j : Fin P.k) :
    sedlCombinedExponent R c j = ∑ i, c i * (R i).exp j :=
  rfl

/-- The combined exponent `r := ∑ i, c i * (R i).r` of `γ`. -/
def sedlCombinedR (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) : ℤ :=
  ∑ i, c i * (R i).r

/-- The combined exponent `s := ∑ i, c i * (R i).s` of `α`. -/
def sedlCombinedS (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) : ℤ :=
  ∑ i, c i * (R i).s

/-- The combined shift `δ := ∏ i, (R i).δ ^ (c i)`. -/
def sedlCombinedDelta (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) : (ZMod p)ˣ :=
  ∏ i, (R i).δ ^ (c i)

/-- The combined data satisfy `γ^r α^s δ = π₁^{e₁} ⋯ π_k^{e_k}` for the combined exponent
vector `e := sedlCombinedExponent R c`. -/
theorem sedlCombined_relation (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) :
    γ ^ sedlCombinedR R c * α ^ sedlCombinedS R c * sedlCombinedDelta R c
      = ∏ j, π (P.primes j) ^ (sedlCombinedExponent R c j) :=
  sorry

/-- The combined shift `δ := ∏ i, (R i).δ ^ (c i)` lies in `H`, since each `(R i).δ` does. -/
theorem sedlCombinedDelta_mem_H (R : Fin (P.k + 1) → SedlRelation p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) :
    sedlCombinedDelta R c ∈ H :=
  sorry

end Ch15

end
