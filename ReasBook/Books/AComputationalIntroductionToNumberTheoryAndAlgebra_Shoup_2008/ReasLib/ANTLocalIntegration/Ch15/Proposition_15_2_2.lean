/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_2_2_Assembled

/-!
# Proposition 15.2.2: assembling the Stage-1 relations of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. Raise each Stage-1 relation (15.2)
`γ^{rᵢ} α^{sᵢ} δᵢ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`, `i = 1, …, k + 1`, to the power `cᵢ`, and multiply
them all together. The result is

`γ^r α^s δ = π₁^{e₁} ⋯ π_k^{e_k}`,

where `r := ∑ᵢ cᵢ rᵢ`, `s := ∑ᵢ cᵢ sᵢ`, `δ := ∏ᵢ δᵢ^{cᵢ}`, and `eⱼ := ∑ᵢ cᵢ eᵢⱼ`. These
combined data are owned by `Ch15.sedlCombinedR`, `Ch15.sedlCombinedS`,
`Ch15.sedlCombinedDelta`, and `Ch15.sedlCombinedExponent`, and the assembled equality by
`Ch15.sedlCombined_relation`.

The source indices `1, …, k + 1` are represented by `i : Fin (P.k + 1)`; the coefficients `cᵢ`
are the Gaussian-elimination coefficients, which lie in `{0, …, q - 1}`, but the assembled
equality holds for arbitrary integer coefficients.
-/

open Finset

public section

namespace Ch15

variable {p : ℕ} {γ α : (ZMod p)ˣ} {H : Subgroup (ZMod p)ˣ}
  {P : SedlPrimes p} {π : ℕ → (ZMod p)ˣ}

/-- Proposition 15.2.2: raising each relation (15.2) of the `k + 1`-member Stage-1 family `S` to
the power `cᵢ` and multiplying yields `γ^r α^s δ = ∏ j, π (P.primes j) ^ (e j)`, where
`r := ∑ i, c i * (S.rel i).r`, `s := ∑ i, c i * (S.rel i).s`,
`δ := ∏ i, (S.rel i).δ ^ (c i)`, and `e j := ∑ i, c i * (S.rel i).exp j`. -/
theorem sedlStageOneFamilyAssembled (S : SedlRelations p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) :
    γ ^ sedlCombinedR S.rel c * α ^ sedlCombinedS S.rel c * sedlCombinedDelta S.rel c
      = ∏ j, π (P.primes j) ^ (sedlCombinedExponent S.rel c j) :=
  sorry

/-- Companion to Proposition 15.2.2: the assembled shift `δ := ∏ i, (S.rel i).δ ^ (c i)` of the
Stage-1 family again lies in `H`. -/
theorem sedlStageOneFamilyDelta_mem_H (S : SedlRelations p γ α H P π)
    (c : Fin (P.k + 1) → ℤ) :
    sedlCombinedDelta S.rel c ∈ H :=
  sorry

end Ch15

end

-- Proposition 15.2.2 reuses the assembled-data owners.
#check @Ch15.sedlCombinedR
#check @Ch15.sedlCombinedS
#check @Ch15.sedlCombinedDelta
#check @Ch15.sedlCombinedExponent
#check @Ch15.sedlCombinedExponent_apply
#check @Ch15.sedlCombined_relation
#check @Ch15.sedlCombinedDelta_mem_H
#check @Ch15.SedlRelations
#check @Ch15.sedlRelations_relation
