/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_2_Relations

/-!
# Exercise 15.2.2: the first stage of Algorithm SEDL

Shoup, §15.2 *An algorithm for discrete logarithms*. In the first stage the algorithm finds
relations

> `γ^{rᵢ} α^{sᵢ} δᵢ = π₁^{eᵢ₁} ⋯ π_k^{eᵢ_k}`   (15.2)

for `i = 1, …, k + 1`, where `rᵢ, sᵢ, eᵢ₁, …, eᵢ_k ∈ ℤ` and `δᵢ ∈ H` for each `i`.

The single relation (15.2) is the reusable owner `Ch15.SedlRelation`, the prime enumeration
`p₁, …, p_k` up to `y` with `πⱼ = [pⱼ]_p` is `Ch15.SedlPrimes`, the standing §15.2 data
(`p`, `q`, `γ` generating `G`, `α ∈ G`, `H = (powMonoidHom q).range`) are `Ch15.SedlSetup`, and the
`k + 1`-indexed family of relations is the source-facing `Ch15.SedlRelations`; all live in the
foundation module `Ch15.Exercise_15_2_2_Relations`.
-/

public section

namespace Ch15

/-- Exercise 15.2.2: the first stage of Algorithm SEDL collects `k + 1` relations (15.2),
`γ^{rᵢ} α^{sᵢ} δᵢ = ∏ j, π (P.primes j) ^ (eᵢ j)` with integer exponents `rᵢ, sᵢ, eᵢⱼ` and shifts
`δᵢ ∈ H`, indexed by `i = 1, …, k + 1` (zero-based `i : Fin (P.k + 1)`), over an enumeration `P`
of the primes up to the smoothness parameter `y` with `πⱼ = [pⱼ]_p` and `H` the subgroup of
`m = (p - 1) / q`-th powers. -/
abbrev SedlStageOneRelations (p : ℕ) (γ α : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ) :=
  SedlRelations p γ α H P π

/-- Exercise 15.2.2 (1): the displayed equation (15.2) for the `i`-th relation of a Stage-1
family, `γ^{rᵢ} α^{sᵢ} δᵢ = ∏ j, π (P.primes j)^{eᵢⱼ}`, with integer exponents `rᵢ, sᵢ` and
exponent vector `eᵢ`, for every `i : Fin (P.k + 1)`. -/
theorem sedlStageOneRelations_relation (p : ℕ) (γ α : (ZMod p)ˣ)
    (H : Subgroup (ZMod p)ˣ) (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ)
    (S : SedlStageOneRelations p γ α H P π) (i : Fin (P.k + 1)) :
    γ ^ (S.rel i).r * α ^ (S.rel i).s * (S.rel i).δ
      = ∏ j, π (P.primes j) ^ ((S.rel i).exp j) :=
  sorry

/-- Exercise 15.2.2 (2): the shift `δᵢ` of the `i`-th relation of a Stage-1 family lies in the
subgroup `H`, for every `i : Fin (P.k + 1)`. -/
theorem sedlStageOneRelations_shift_mem_H (p : ℕ) (γ α : (ZMod p)ˣ)
    (H : Subgroup (ZMod p)ˣ) (P : SedlPrimes p) (π : ℕ → (ZMod p)ˣ)
    (S : SedlStageOneRelations p γ α H P π) (i : Fin (P.k + 1)) :
    (S.rel i).δ ∈ H :=
  sorry

end Ch15

end

-- The relation owner (15.2), the SEDL prime enumeration and setup, the relation family, and the
-- canonical owners reused by Exercise 15.2.2.
#check @Ch15.SedlPrimes
#check @Ch15.SedlPrimes.pi
#check @Ch15.SedlPrimes.coe_pi
#check @Ch15.SedlRelation
#check @Ch15.SedlRelation.bmake
#check @Ch15.SedlRelation.exp
#check @Ch15.SedlRelations
#check @Ch15.sedlRelations_relation
#check @Ch15.sedlRelations_shift_mem_H
#check @Ch15.SedlSetup
#check @Ch15.discreteLogShiftMem_iff
