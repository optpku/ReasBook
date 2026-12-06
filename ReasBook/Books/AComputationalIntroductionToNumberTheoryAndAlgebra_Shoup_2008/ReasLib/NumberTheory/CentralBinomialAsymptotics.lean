/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Asymptotics of the central binomial coefficient

The central binomial coefficient `Nat.centralBinom m = (2 * m).choose m` grows like
`2 ^ (2 * m) / Real.sqrt m`: it is `Θ(2 ^ (2 * m) / √m)` as `m → ∞`. This module records the
two-sided asymptotic order along `Filter.atTop` on `ℕ`, its two one-sided `IsBigO` halves, and
the equivalent explicit two-sided constant form.

The estimates follow from Stirling's approximation `n! = Θ((n / e) ^ n * √n)` applied to
`(2 * m)!` and to `m!`; that input is used only in the proofs and is therefore not a hypothesis
of any statement below.
-/

@[expose] public section

open Filter Real Asymptotics

namespace Nat

/-- The central binomial coefficient satisfies `C(2m, m) = Θ(2 ^ (2 * m) / √m)` as `m → ∞`,
i.e. `(fun m ↦ (centralBinom m : ℝ)) =Θ[atTop] (fun m ↦ 2 ^ (2 * m) / Real.sqrt m)`. -/
theorem centralBinom_isTheta_four_pow_div_sqrt :
    IsTheta atTop (fun m : ℕ ↦ (centralBinom m : ℝ))
      (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / Real.sqrt m) :=
  sorry

/-- Upper-order half of the central binomial estimate: the central binomial coefficient is
`O(2 ^ (2 * m) / √m)`, i.e. `C(2m, m) ≤ C · 2 ^ (2 * m) / √m` for a constant `C ≥ 0` and all
sufficiently large `m`. -/
theorem centralBinom_isBigO_four_pow_div_sqrt :
    IsBigO atTop (fun m : ℕ ↦ (centralBinom m : ℝ))
      (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / Real.sqrt m) :=
  sorry

/-- Lower-order half of the central binomial estimate: `2 ^ (2 * m) / √m` is `O(C(2m, m))`,
the direction asserting that the central binomial coefficient is not asymptotically smaller than
`2 ^ (2 * m) / √m`. -/
theorem four_pow_div_sqrt_isBigO_centralBinom :
    IsBigO atTop (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / Real.sqrt m)
      (fun m : ℕ ↦ (centralBinom m : ℝ)) :=
  sorry

/-- Explicit two-sided constant form of the central binomial estimate: there are positive real
constants `c₁, c₂` with `c₁ * 2 ^ (2 * m) / √m ≤ C(2m, m) ≤ c₂ * 2 ^ (2 * m) / √m` for all
sufficiently large `m`. This makes the implicit constants of
`Nat.centralBinom_isTheta_four_pow_div_sqrt` explicit. -/
theorem centralBinom_isThetaWith_four_pow_div_sqrt :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ (m : ℕ) in atTop,
        c₁ * ((2 : ℝ) ^ (2 * m) / Real.sqrt m) ≤ (centralBinom m : ℝ) ∧
          (centralBinom m : ℝ) ≤ c₂ * ((2 : ℝ) ^ (2 * m) / Real.sqrt m) :=
  sorry

end Nat
