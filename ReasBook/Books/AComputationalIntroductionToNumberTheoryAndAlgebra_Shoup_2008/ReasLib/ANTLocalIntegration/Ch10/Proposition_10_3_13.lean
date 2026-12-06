/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_13_PrimeInterval
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Proposition 10.3.13: the ℓ-bit Miller–Rabin failure bound

Source (Shoup, §10.3.3, Proposition 10.3.13): using exactly the same reasoning as in §10.3.1 one
obtains, for the ℓ-bit Miller–Rabin failure probability `γ′(ℓ, k)` of Algorithm `RP′`,

`γ′(ℓ, k) ≤ 4^(-k) · 2^(ℓ-1) / (π(2^ℓ) - π(2^(ℓ-1))) = O(4^(-k) ℓ)`,

where `π` is the prime-counting function of §5.1 and `O` is the implicit-constant asymptotic order
of §3.2 along `ℓ → ∞`. This is the analogue of the §10.3.1 bound `γ(m, k) ≤ 4^(-k)(m-1)/π(m)`,
with the interval `{2, …, m}` replaced by the ℓ-bit interval `{2^(ℓ-1), …, 2^ℓ - 1}`.

The concrete failure datum `γ′(ℓ, k)` is owned by the imported
`Ch10.probCompositeRPBit`; the ℓ-bit prime count `π(2^ℓ) - π(2^(ℓ-1))` is owned by the imported
`Ch10.twoPowPrimeCount`. This file holds only the labelled source-facing inequality and its
asymptotic readings.
-/

@[expose] public section

open Filter
open scoped Asymptotics

namespace Ch10

/-- Proposition 10.3.13 (1): for the ℓ-bit Miller–Rabin failure probability `γ′(ℓ, k)` of Algorithm
`RP′` (which resamples `n ∈ {2^(ℓ-1), …, 2^ℓ - 1}` until `IsPrime(n) = MR(n, k)` returns true), the
same reasoning as §10.3.1 gives
`γ′(ℓ, k) ≤ 4^(-k) · 2^(ℓ-1) / (π(2^ℓ) - π(2^(ℓ-1)))` for every `ℓ ≥ 2` and `k ≥ 1`, where `π` is
the prime-counting function and `π(2^ℓ) - π(2^(ℓ-1))` is the ℓ-bit prime count
`Ch10.twoPowPrimeCount ℓ` (positive for `ℓ ≥ 2` by `Ch10.twoPowPrimeCount_pos`). -/
theorem probCompositeRPBit_le_primeDensity (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) :
    probCompositeRPBit l k ≤
      (4 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) ^ (l - 1) / (twoPowPrimeCount l : ℝ)) :=
  sorry

/-- Proposition 10.3.13 (2): the bound of (1) reads asymptotically as
`γ′(ℓ, k) = O(4^(-k) ℓ)` along `ℓ → ∞` for a fixed round parameter `k`, i.e.
`(fun ℓ ↦ γ′(ℓ, k)) =O[atTop] (fun ℓ ↦ 4^(-k) · ℓ)`. The factor `4^(-k)` is kept explicit so that
the source's `k`-dependence is preserved. -/
theorem probCompositeRPBit_isBigO_fourPowNeg_mul (k : ℕ) :
    Asymptotics.IsBigO atTop (fun l : ℕ ↦ probCompositeRPBit l k)
      (fun l : ℕ ↦ (4 : ℝ) ^ (-(k : ℤ)) * (l : ℝ)) :=
  sorry

/-- Proposition 10.3.13 (2) in explicit-constant form: there is a positive real constant `C` with
`γ′(ℓ, k) ≤ C · 4^(-k) · ℓ` for all sufficiently large `ℓ`, the numeric reading of the
implicit-constant estimate `γ′(ℓ, k) = O(4^(-k) ℓ)` for a fixed round parameter `k`. -/
theorem probCompositeRPBit_isBigOWith_fourPowNeg_mul (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsBigOWith C atTop (fun l : ℕ ↦ probCompositeRPBit l k)
        (fun l : ℕ ↦ (4 : ℝ) ^ (-(k : ℤ)) * (l : ℝ)) :=
  sorry

end Ch10
