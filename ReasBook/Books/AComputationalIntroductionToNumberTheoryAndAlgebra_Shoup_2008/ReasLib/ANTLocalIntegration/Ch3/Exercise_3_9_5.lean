/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_9_1_WellBehaved
public import Mathlib.Data.Nat.Size

/-!
# Exercise 3.44: the `len`-cost power law is a well-behaved complexity function

Section 3.5 of the source compares the fast integer-multiplication algorithms under the standing
hypothesis "that we have an algorithm that multiplies two integers of length at most `ℓ` in time at
most `M (ℓ)`", with `M` a well-behaved complexity function (Definition 3.9.1, formalized as
`WellBehavedComplexity.WellBehaved`). Exercise 3.44 supplies the model that carries the chapter's
own bit-length factor: for real constants `α > 0`, `β ≥ 1`, `γ ≥ 0`, `δ ≥ 0`, the function
`M (ℓ) := α · ℓ ^ β · len ℓ ^ γ · len (len ℓ) ^ δ` is well behaved.

Following the chapter's `len` reading (`len = Nat.size`, see `Ch3/Definition_3_7_1.lean`), the
reusable data owner is the concrete definition `powerLawLen`, and the labeled source assertion is
the theorem `wellBehaved_powerLawLen`. Because `β ≥ 1` the `ℓ ^ β` factor is subadditive up to the
constant `2 ^ β`, and because `γ, δ ≥ 0` both `len` factors are positive and nondecreasing on the
positive integers, so on the positive integers the subadditivity constant of the source can be
taken to be `2 ^ β * 4 ^ (γ + δ)`.
-/

public section

namespace WellBehavedComplexity

/-- The source's `len`-cost power law of Exercise 3.44 on the chapter's reading `len = Nat.size`:
`M (ℓ) := α * ℓ ^ β * (Nat.size ℓ) ^ γ * (Nat.size (Nat.size ℓ)) ^ δ`. This is the concrete
formula owner, reused by the labeled well-behavedness theorem `wellBehaved_powerLawLen` and by any
later running-time statement whose cost carries the `len` and `len (len ·)` factors. -/
noncomputable def powerLawLen (α β γ δ : ℝ) : ℕ → ℝ :=
  fun ℓ ↦ α * (ℓ : ℝ) ^ β * (ℓ.size : ℝ) ^ γ * ((ℓ.size).size : ℝ) ^ δ

/-- The defining value of `powerLawLen`: at a length `ℓ` it is
`α * ℓ ^ β * (Nat.size ℓ) ^ γ * (Nat.size (Nat.size ℓ)) ^ δ`. Unfolding companion for
`WellBehavedComplexity.powerLawLen`. -/
theorem powerLawLen_apply (α β γ δ : ℝ) (ℓ : ℕ) :
    powerLawLen α β γ δ ℓ
      = α * (ℓ : ℝ) ^ β * (ℓ.size : ℝ) ^ γ * ((ℓ.size).size : ℝ) ^ δ :=
  sorry

/-- Exercise 3.9.5 (source Exercise 3.44). For real constants `α > 0`, `β ≥ 1`, `γ ≥ 0`,
`δ ≥ 0`, the function
`M (ℓ) := α * ℓ ^ β * len (ℓ) ^ γ * len (len ℓ) ^ δ`, with the chapter's `len = Nat.size` reading,
is a well-behaved complexity function in the sense of Definition 3.9.1,
`WellBehavedComplexity.WellBehaved`: it is positive on positive integers, satisfies the lower bound
`M a + M b ≤ M (a + b)`, and admits a subadditivity constant in the upper bound
`M (a + b) ≤ c * (M a + M b)`; the constant `2 ^ β * 4 ^ (γ + δ)` works, and its exact value is
exposed only existentially through `WellBehavedComplexity.WellBehaved`. -/
theorem wellBehaved_powerLawLen (α β γ δ : ℝ) (hα : 0 < α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) : WellBehaved (powerLawLen α β γ δ) :=
  sorry

/-- The source's first defining condition for the `len`-cost power law: `powerLawLen α β γ δ` is
positive at every positive length. Only `α > 0`, `γ ≥ 0`, `δ ≥ 0` are needed here; the exponent `β`
plays no role. -/
theorem powerLawLen_pos (α β γ δ : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : 0 < powerLawLen α β γ δ ℓ :=
  sorry

/-- The defining content of Exercise 3.44's `len`-cost power law, exhibiting the three source laws
together: positivity on the positive integers, the lower bound
`M a + M b ≤ M (a + b)`, and the existence of a subadditivity constant for the upper bound
`M (a + b) ≤ γ_M * (M a + M b)`. Source-semantic `_spec` companion for
`WellBehavedComplexity.powerLawLen`, mirroring `WellBehavedComplexity.spec`. -/
theorem powerLawLen_spec (α β γ δ : ℝ) (hα : 0 < α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ)
    (hδ : 0 ≤ δ) :
    (∀ a : ℕ, 0 < a → 0 < powerLawLen α β γ δ a) ∧
        (∀ a b : ℕ, 0 < a → 0 < b →
          powerLawLen α β γ δ a + powerLawLen α β γ δ b ≤ powerLawLen α β γ δ (a + b)) ∧
      ∃ c : ℝ, ∀ a b : ℕ, 0 < a → 0 < b →
        powerLawLen α β γ δ (a + b) ≤ c * (powerLawLen α β γ δ a + powerLawLen α β γ δ b) :=
  sorry

/-- Bridge to the chapter's single-factor power-law model: when `γ = δ = 0` the two `len` factors
of `powerLawLen` drop out, and the formula specializes to the existing
`WellBehavedComplexity.powerLaw` model `M (ℓ) := α * ℓ ^ β`. Also the value at `ℓ = 0` is `0`,
matching `Nat.size 0 = 0`. -/
theorem powerLawLen_eq_powerLaw_of_zero (α β : ℝ) :
    powerLawLen α β 0 0 = fun ℓ : ℕ ↦ α * (ℓ : ℝ) ^ β :=
  sorry

end WellBehavedComplexity

end
