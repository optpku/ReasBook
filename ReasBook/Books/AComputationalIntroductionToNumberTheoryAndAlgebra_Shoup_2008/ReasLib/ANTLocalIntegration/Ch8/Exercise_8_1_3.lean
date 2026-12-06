/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_1_3_DivisibilityCount
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw

/-!
# Exercise 8.1.3 — the probability that a uniform draw from `{1, …, m}` is divisible by 4, 5, or 6

Source (Shoup §8.1, `EXERCISE 8.3`): for a positive integer `m`, let `α(m)` be the probability that
a number chosen at random from `{1, …, m}` is divisible by either `4`, `5`, or `6`. The exercise asks
for an exact formula for `α(m)` and for the asymptotic `α(m) = 14/30 + O(1/m)`.

The source's `α(m)` is formalized as the explicit finite average `Nat.visibleDivisibleCount m`, the
ratio of the count `Nat.divisibleCount m` of qualifying integers in `{1, …, m}` to `m`. Both
`Nat.divisibleCount` and `Nat.visibleDivisibleCount` live in the item-owned foundation module
`Ch8.Exercise_8_1_3_DivisibilityCount`; the labeled entries below are the source-facing statements.

The literal constant `14/30` is kept exactly as printed in the source (it is not reduced to `8/15`);
`14/30` is the overflow-free count `28` out of `60` over the joint residue period `60`, and the
count of a full residue block is exactly `28`, so `28/60 = 14/30` is the limiting density.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ProbabilityTheory

@[expose] public section

universe u

/-- Exercise 8.1.3 (1) — exact formula for `α(m)`. For a positive integer `m`, the count of
integers in `{1, …, m}` divisible by either `4`, `5`, or `6` is the block-periodic count
`(m / 60) · 28` from the full residue blocks of length `60` — each length-`60` block contributes the
joint period count `28` of `4`, `5`, and `6` — plus the remainder count
`Nat.count Nat.DivisibleByFourFiveSix (m % 60)` over the partial block of length `m % 60`.
Equivalently the source's probability is
`α(m) = Nat.visibleDivisibleCount m = (Nat.divisibleCount m : ℝ) / m`, so the exact formula reads
`m * Nat.visibleDivisibleCount m = ((m / 60) * 28) +`
`#(Icc 1 (m % 60)).filter Nat.DivisibleByFourFiveSix`. -/
theorem Exercise_8_1_3_exact_formula (m : ℕ) (hm : 1 ≤ m) :
    m * Nat.visibleDivisibleCount m =
      ((m / 60) * 28 : ℕ) +
        #{k ∈ Finset.Icc 1 (m % 60) | Nat.DivisibleByFourFiveSix k} :=
  sorry

/-- Exercise 8.1.3 (2) — asymptotic. `α(m) = 14/30 + O(1/m)`, i.e.
`(fun m ↦ Nat.visibleDivisibleCount m - 14/30) =O[atTop] (fun m ↦ 1/(m:ℝ))`. This is the source's
`α(m) = 14/30 + O(1/m)` in the finite-average reading. -/
theorem Exercise_8_1_3_isBigO :
    (fun m : ℕ ↦ Nat.visibleDivisibleCount m - (14 : ℝ) / 30) =O[atTop]
      (fun m : ℕ ↦ (1 / (m : ℝ))) :=
  sorry

/-- Exercise 8.1.3 (3) — probability reading. If `N : Ω → ℕ` is uniformly distributed over
`{1, …, m}` under a probability measure `μ`, i.e. `HasLaw N (uniformOn ({1, …, m} : Set ℕ)) μ` with
`m ≥ 1`, then the probability that the drawn number is divisible by either `4`, `5`, or `6`, namely
the real probability `(μ {ω | Nat.DivisibleByFourFiveSix (N ω)}).toReal`, equals the finite average
`(Nat.divisibleCount m : ℝ) / m = Nat.visibleDivisibleCount m`. This is the source's `α(m)` as an
actual drawing probability. -/
theorem Exercise_8_1_3_uniform_prob {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m) {N : Ω → ℕ}
    (hN : HasLaw N (uniformOn ((Finset.Icc 1 m : Finset ℕ) : Set ℕ)) μ) :
    (μ {ω | Nat.DivisibleByFourFiveSix (N ω)}).toReal = Nat.visibleDivisibleCount m :=
  sorry

end

/-! Canonical mathlib/project owners reused by this item:
* `Nat.filter_Ico_card_eq_of_periodic` owns the one-block periodic count over a length-`60` residue
  block, the tool behind `Nat.divisibleCount_isPeriodicMod60`;
* `Nat.count` owns the remainder count `#(Icc 1 n).filter p` over one partial block;
* `ProbabilityTheory.uniformOn` owns the uniform law on `{1, …, m}`;
* `ProbabilityTheory.HasLaw` owns `N ~ uniformOn {1, …, m}`;
* `Asymptotics.IsBigO` (written `=O[atTop]`) and `Asymptotics.IsBigOWith` own the `O(1/m)` reading
  of the asymptotic claim;
* `Finset.Icc` owns the source's range `{1, …, m}`. -/
#check @Nat.filter_Ico_card_eq_of_periodic
#check @Nat.count
#check @Nat.count_eq_card_filter_range
#check @Asymptotics.IsBigO
#check @Asymptotics.IsBigOWith
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.HasLaw
