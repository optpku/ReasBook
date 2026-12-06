/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_6_Dice

/-!
# Sum events of the two-dice experiment

The source family of events `𝒟 ℓ` of Example 8.11: `𝒟 ℓ` is the event that the two dice sum
to `ℓ`. This is the one genuinely new object introduced by the example, defined over the fixed
sample space `Dice.Space` of the two-dice experiment (`Dice.Space`, `Dice.distribution`) and
placed next to the existing events `Dice.firstDie`, `Dice.secondDie`, `Dice.appearsOnEither`.
Later Chapter 8 items that condition on the sum (Example 8.12, Exercise 8.9) import this module
directly rather than the full source-facing example.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- Physical faces 1 through 6 are indexed by 0 through 5 in `Fin 6`. -/
def faceValueNat (k : Fin 6) : ℕ := k.val + 1

/-- The physical total of the two rolls. -/
def faceTotal (p : Space) : ℕ := faceValueNat p.1 + faceValueNat p.2

/-- The event `𝒟 ℓ` that the two dice sum to `ℓ`: the set of pairs `(s, t)` with `s + t = ℓ`.
The source restricts `ℓ` to `2, …, 12`; this definition is total on `ℕ`, and for `ℓ` outside that
range it is the empty event (no pair of dice sums to such an `ℓ`). -/
def sumIs (ℓ : ℕ) : Set Space := {p | faceTotal p = ℓ}

/-- Membership in the sum event `𝒟 ℓ`. -/
@[simp] theorem mem_sumIs {ℓ : ℕ} {p : Space} :
    p ∈ sumIs ℓ ↔ faceTotal p = ℓ := Iff.rfl

/-- The sum event `𝒟 ℓ` is finite, being a subset of the finite sample space `Ω`. -/
theorem sumIs_finite (ℓ : ℕ) : (sumIs ℓ).Finite := sorry

/-- The cardinality `N_ℓ` of the sum event `𝒟 ℓ` is the number of pairs `(s, t)` with `s + t = ℓ`,
equivalently the number of `p : Space` satisfying `p.1 + p.2 = ℓ`. -/
theorem sumIs_card (ℓ : ℕ) :
    (sumIs ℓ).ncard = (Finset.univ.filter (fun p : Space => faceTotal p = ℓ)).card :=
  sorry

/-- The probability of the sum event is the ratio `N_ℓ / 36` of its cardinality to `#Ω = 36`. -/
theorem distribution_sumIs (ℓ : ℕ) :
    distribution (sumIs ℓ) = ((sumIs ℓ).ncard : ℝ≥0∞) / 36 := sorry

/-- For sums `4` and `5` the sum event has positive probability, so conditioning on it yields a
genuine probability measure (`ProbabilityTheory.cond_isProbabilityMeasure`). -/
theorem distribution_sumIs_pos (ℓ : ℕ) (hℓ : ℓ = 4 ∨ ℓ = 5) :
    (0 : ℝ≥0∞) < distribution (sumIs ℓ) := sorry

/-- The diagonal lengths in the source's two-dice table. -/
theorem sumIs_card_formula (ℓ : ℕ) :
    (sumIs ℓ).ncard = if 2 ≤ ℓ ∧ ℓ ≤ 12 then min (ℓ - 1) (13 - ℓ) else 0 := by sorry

end Dice
