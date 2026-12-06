/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_2_2_Assembled
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_2_3_ExponentCosets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_2_3_GaussianCoefficients

/-!
# Remark 15.2.3: the combined exponent vector of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. After Gaussian elimination over `ZMod q`
produces coefficients `c₁, …, c_{k+1} ∈ {0, …, q - 1}`, not all zero, among the reduced
Stage-1 relation vectors `v̄ᵢ`, the combined exponent vector is
`(e₁, …, e_k) := c₁ v₁ + ⋯ + c_{k+1} v_{k+1} ∈ qℤ^k`, where
`vᵢ = (eᵢ₁, …, eᵢ_k) ∈ ℤ^k` is the
exponent vector of the `i`-th relation (15.2), `sedlCombinedExponent R c` in this development,
and `qℤ^k` is `Ch15.sedlExponentCosets (q : ℤ) P.k`.

The existence of the Gaussian-elimination coefficients `c`, their bound, and their
nontriviality come from linear dependence of `k + 1` vectors in `(ZMod q)^k`
(`Ch15.exists_sedlCoefficient_dependence`).
-/

open Finset

public section

namespace Ch15

variable {p q : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
  {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}

/-- Remark 15.2.3: Gaussian elimination over `ZMod q` on the `k + 1` reduced relation vectors
`v̄ᵢ = ([eᵢ₁], …, [eᵢ_k])` produces integers `c₁, …, c_{k+1} ∈ {0, …, q - 1}`, not all zero,
for which the combined exponent vector
`(e₁, …, e_k) := c₁ v₁ + ⋯ + c_{k+1} v_{k+1} = Ch15.sedlCombinedExponent R c` lies in
`qℤ^{×k} = Ch15.sedlExponentCosets (q : ℤ) P.k`. -/
theorem exists_sedlCombinedExponent_mem (hq : 0 < q) [Fact q.Prime]
    (R : Fin (P.k + 1) → SedlRelation p γ α H P π) :
    ∃ c : Fin (P.k + 1) → ℤ, (∀ i, 0 ≤ c i ∧ c i < (q : ℤ)) ∧ c ≠ 0 ∧
      sedlCombinedExponent R c ∈ sedlExponentCosets (q : ℤ) P.k :=
  sorry

/-- Remark 15.2.3: Gaussian elimination over `ZMod q` on the `k + 1` reduced relation vectors
produces integers `c₁, …, c_{k+1} ∈ {0, …, q - 1}`, not all zero, such that every coordinate
`eⱼ = ∑ᵢ cᵢ eᵢⱼ` of the combined exponent vector is divisible by `q`, i.e.
`(e₁, …, e_k) ∈ qℤ^{×k}` written coordinatewise. -/
theorem exists_sedlCombinedExponent_dvd (hq : 0 < q) [Fact q.Prime]
    (R : Fin (P.k + 1) → SedlRelation p γ α H P π) :
    ∃ c : Fin (P.k + 1) → ℤ, (∀ i, 0 ≤ c i ∧ c i < (q : ℤ)) ∧ c ≠ 0 ∧
      ∀ j, (q : ℤ) ∣ sedlCombinedExponent R c j :=
  sorry

/-- Remark 15.2.3: the Gaussian-elimination coefficient datum of the second stage exists; it
packages the bounded nontrivial family `c` together with the reduced dependence
`∑ᵢ [cᵢ] • v̄ᵢ = 0` over `ZMod q`. -/
theorem exists_sedlGaussianCoefficients (hq : 0 < q) [Fact q.Prime]
    (R : Fin (P.k + 1) → SedlRelation p γ α H P π) :
    Nonempty (SedlGaussianCoefficients q R) :=
  sorry

end Ch15

end
