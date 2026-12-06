/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.CentralBinomialAsymptotics

/-!
# Exercise 5.3.13: `C(2m, m) = Θ(2^{2m}/√m)`

Source (Shoup, §5.3, Exercise 5.16): use Stirling's approximation (Exercise 5.15) to show that
the central binomial coefficient satisfies `C(2m, m) = Θ(2^{2m}/√m)`.

This is the source-facing entry. The book's `C(2m, m)` is the canonical central binomial
coefficient `Nat.centralBinom`, related to the textbook notation by
`Nat.centralBinom_eq_two_mul_choose`, and the book's `Θ` is the two-sided asymptotic order
`Asymptotics.IsTheta` along `Filter.atTop` on `ℕ`. The `Θ` assertion, its two one-sided halves and
the explicit-constant eventual form are owned by the reusable module
`ReasLib.NumberTheory.CentralBinomialAsymptotics` as `Nat.centralBinom_isTheta_four_pow_div_sqrt`
and its companions, which the labeled `#check` block below records.
-/

@[expose] public section

open Filter Real

namespace Nat

open Asymptotics

/- Exercise 5.3.13: the canonical owners identified by the source. The book's `C(2m, m)` is
mathlib's `Nat.centralBinom m = (2 * m).choose m` and the book's `Θ` is `Asymptotics.IsTheta`
along `atTop` on `ℕ`; the order, its two one-sided halves and their explicit-constant form live in
`ReasLib.NumberTheory.CentralBinomialAsymptotics`. No alias is introduced here. -/
#check (centralBinom_isTheta_four_pow_div_sqrt :
    IsTheta atTop (fun m : ℕ ↦ (centralBinom m : ℝ))
      (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / Real.sqrt m))
#check (centralBinom_isBigO_four_pow_div_sqrt :
    IsBigO atTop (fun m : ℕ ↦ (centralBinom m : ℝ))
      (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / Real.sqrt m))
#check (four_pow_div_sqrt_isBigO_centralBinom :
    IsBigO atTop (fun m : ℕ ↦ (2 : ℝ) ^ (2 * m) / Real.sqrt m)
      (fun m : ℕ ↦ (centralBinom m : ℝ)))
#check (centralBinom_isThetaWith_four_pow_div_sqrt :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ (m : ℕ) in atTop,
        c₁ * ((2 : ℝ) ^ (2 * m) / Real.sqrt m) ≤ (centralBinom m : ℝ) ∧
          (centralBinom m : ℝ) ≤ c₂ * ((2 : ℝ) ^ (2 * m) / Real.sqrt m))
#check Nat.centralBinom_eq_two_mul_choose

end Nat
