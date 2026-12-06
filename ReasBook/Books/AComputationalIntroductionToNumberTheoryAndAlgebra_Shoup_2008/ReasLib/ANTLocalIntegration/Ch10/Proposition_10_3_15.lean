/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit

/-!
# Proposition 10.3.15: the ℓ-bit Miller–Rabin failure bound

Source (Shoup, §10.3.3, Proposition 10.3.15): using exactly the same reasoning as the derivation of
(10.7), one sees that for the ℓ-bit Miller–Rabin failure probability `γ′(ℓ, k)` of Algorithm `RP′`
(§10.3.3),

`γ′(ℓ, k) ≤ γ′(ℓ, 1) / (1 - γ′(ℓ, 1)) · 4^(-k+1)`.

The concrete failure datum `Ch10.probCompositeRPBit` (`γ′(ℓ, k)`), together with the positivity of
its denominator `1 - γ′(ℓ, 1)`, is owned by the imported foundation module
`Ch10.Proposition_10_3_15_ProbCompositeRPBit`. This file holds only the labelled source-facing
inequality and its `k = 1` specialization.
-/

@[expose] public section

namespace Ch10

/-- Proposition 10.3.15 (1): for the ℓ-bit Miller–Rabin failure probability `γ′(ℓ, k)` of Algorithm
`RP′` (which resamples `n ∈ {2^(ℓ-1), …, 2^ℓ - 1}` until `IsPrime(n) = MR(n, k)` returns true), the
same doubling argument as the derivation of (10.7) gives
`γ′(ℓ, k) ≤ γ′(ℓ, 1) / (1 - γ′(ℓ, 1)) · 4^(-k+1)` for every `ℓ ≥ 2` and `k ≥ 1`. The hypothesis
`0 ≤ γ′(ℓ, 1) < 1` makes the denominator `1 - γ′(ℓ, 1)` positive (see
`Ch10.probCompositeRPBit_one_sub_pos`). -/
theorem probCompositeRPBit_le_geometric (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k)
    (h0 : 0 ≤ probCompositeRPBit l 1) (h1 : probCompositeRPBit l 1 < 1) :
    probCompositeRPBit l k ≤
      (probCompositeRPBit l 1 / (1 - probCompositeRPBit l 1)) * (4 : ℝ) ^ (-(k : ℤ) + 1) :=
  sorry

/-- Proposition 10.3.15 (2) (the `k = 1` case): the base case of the doubling argument, `γ′(ℓ, 1) ≤
γ′(ℓ, 1) / (1 - γ′(ℓ, 1)) · 4^0`, the source's remark that `γ′(ℓ, 1)` is small enough that the
geometric factor `4^(-k+1)` makes the bound strong for `k ≥ 1`. -/
theorem probCompositeRPBit_le_geometric_one (l : ℕ) (hl : 2 ≤ l)
    (h0 : 0 ≤ probCompositeRPBit l 1) (h1 : probCompositeRPBit l 1 < 1) :
    probCompositeRPBit l 1 ≤
      (probCompositeRPBit l 1 / (1 - probCompositeRPBit l 1)) * (4 : ℝ) ^ (-(1 : ℤ) + 1) :=
  sorry

end Ch10
