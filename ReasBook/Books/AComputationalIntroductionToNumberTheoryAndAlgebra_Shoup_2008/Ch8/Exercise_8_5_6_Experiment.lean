/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3_Sums

/-!
# The first sum to reach a fixed multiplicity

Independent fair two-dice rolls produce physical sums from 2 to 12. The race stops
at the first round at which any sum has appeared n times. Its events are determined
by a finite prefix, with no later than `raceHorizon n` rolls for positive `n`. The
failure probability is the mass of the complement of the designated sum's winning
event, under the actual product measure of the independent roll stream.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

@[expose] public section

namespace Dice
/-- The finite type of possible sum values of a pair of dice: `0, …, 12`. -/
abbrev SumValue : Type := Fin 13

/-- The sum value of a pair of dice `p`, as an element of the finite type `Dice.SumValue`. -/
def sumValue (p : Space) : SumValue :=
  ⟨faceTotal p, by
    unfold faceTotal faceValueNat
    have := p.1.isLt
    have := p.2.isLt
    omega⟩

/-- The sum value reads off as the physical total of the two dice. -/
theorem sumValue_val (p : Space) :
    (sumValue p).val = faceTotal p := rfl

/-- The sum value of a pair of dice is `ℓ` exactly when `p` lies in the sum event
`Dice.sumIs ℓ`. -/
theorem sumValue_eq_iff_mem_sumIs {p : Space} {ℓ : ℕ} (hℓ : ℓ ≤ 12) :
    sumValue p = ⟨ℓ, by omega⟩ ↔ p ∈ sumIs ℓ := by
  constructor
  · intro h
    rw [mem_sumIs]
    simpa [sumValue_val] using congrArg Fin.val h
  · intro h
    exact Fin.ext (by simpa [sumValue_val] using mem_sumIs.mp h)

/-- The one-roll law of a pair of dice as a probability mass function: the uniform `PMF` on the
`36` sample points, whose measure is `Dice.distribution`. -/
def uniformPair : PMF Space := PMF.uniformOfFintype Space

/-- The uniform pair law, transported to a measure, is the uniform probability measure
`Dice.distribution` of the two-dice experiment. -/
theorem uniformPair_toMeasure : uniformPair.toMeasure = distribution := sorry

/-- The pushforward of the uniform pair law along the sum value map: `Dice.sumLaw v` is the
probability that one roll of a pair of dice has sum value `v`. -/
def sumLaw : PMF SumValue := uniformPair.map sumValue

/-- The mass of the sum law on a value `ℓ` is the mass of the corresponding sum event. -/
theorem sumLaw_apply (ℓ : SumValue) :
    sumLaw ℓ = uniformPair.toMeasure (sumIs ℓ.val) := sorry

/-- The canonical event owner `Dice.sumIs ℓ` is the fibre of `Dice.sumValue` over `ℓ`. -/
theorem sumLaw_fibre (ℓ : SumValue) :
    sumIs ℓ.val = {p : Space | sumValue p = ℓ} := sorry

/-- The masses of the one-round sum law sum to one. -/
theorem sumLaw_tsum_eq_one : ∑' ℓ : SumValue, sumLaw ℓ = 1 := sorry

/-- The probability that the first roll gives a value `s ≠ ℓ` and the next `n` rolls avoid
both `s` and `ℓ`. This auxiliary event does not model the race to a fixed multiplicity. -/
noncomputable def failMass (π : PMF Space) (ℓ : SumValue) (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.erase ℓ, ((π.map sumValue) s).toReal *
    (∑ t ∈ (Finset.univ.erase s).erase ℓ, ((π.map sumValue) t).toReal) ^ n

/-- The sum value `7` of a pair of fair dice. -/
def seven : SumValue := ⟨7, by omega⟩

/-- The sum value of a pair of dice is `7` exactly when the pair belongs to `Dice.sumIs 7`. -/
theorem sumValue_eq_seven {p : Space} : sumValue p = seven ↔ p ∈ sumIs 7 :=
  sumValue_eq_iff_mem_sumIs (by omega)

/-- The sum value `s` of a pair of dice is `7` exactly when `s` is the sum value `seven`. -/
theorem sumValue_val_seven {p : Space} : (sumValue p).val = 7 ↔ sumValue p = seven := sorry

/-- For every one-roll law `π` and sum value `ℓ`, the real mass `∑_{s ≠ ℓ} c_s` that the first
recorded value differs from `ℓ` lies in `[0, 1]`. -/
theorem failMass_mem_Icc (π : PMF Space) (ℓ : SumValue) :
    (∑ s ∈ Finset.univ.erase ℓ, ((π.map sumValue) s).toReal) ∈ Set.Icc 0 1 := sorry

/-- The auxiliary avoidance probability tends to zero when `ℓ` has positive mass. -/
theorem failMass_tendsto (π : PMF Space) (ℓ : SumValue)
    (hπ : 0 < ((π.map sumValue) ℓ).toReal) :
    Filter.Tendsto (fun n ↦ failMass π ℓ n) Filter.atTop (nhds 0) := sorry

/-- Independence of the successive sum values of the roll process when the whole roll stream is
drawn from the genuine countably infinite product `Measure.infinitePi` of one-roll laws. -/
theorem iIndepFun_infinitePi_sumValue {π : PMF Space} :
    iIndepFun (fun k (r : ℕ → Space) ↦ sumValue (r k)) (Measure.infinitePi fun _ ↦ π.toMeasure) :=
  sorry

/-- Under the countably infinite product of the fair one-roll pair law, the first roll has the fair
one-round sum law `Dice.sumLaw`. -/
theorem hasLaw_sumValue_infinitePi :
    @HasLaw (ℕ → Space) SumValue _ _ (fun (r : ℕ → Space) ↦ sumValue (r 0)) sumLaw.toMeasure
      (Measure.infinitePi fun _ ↦ uniformPair.toMeasure) := sorry

/-- The number of times the sum value `v` has been recorded after the first `k` rolls along the
roll process `roll`. -/
def visits {Ω : Type u} (roll : ℕ → Ω → Space) (v : SumValue) (k : ℕ) (ω : Ω) : ℕ :=
  ((Finset.range k).filter (fun j ↦ sumValue (roll j ω) = v)).card

/-- The sum value `v` has already been recorded `n` times after the first `k` rolls. -/
def gone {Ω : Type u} (roll : ℕ → Ω → Space) (n : ℕ) (v : SumValue) (k : ℕ) : Set Ω :=
  {ω | n ≤ visits roll v k ω}

/-- A pigeonhole bound on the first round to reach multiplicity `n`. -/
def raceHorizon (n : ℕ) : ℕ :=
  if n = 0 then 0 else Fintype.card SumValue * (n - 1) + 1

/-- Sum `v` wins when it reaches `n` at the first stopping round. -/
def firstHitEvent {Ω : Type u} (roll : ℕ → Ω → Space) (n : ℕ) (v : SumValue) : Set Ω :=
  {ω | ∃ k < raceHorizon n, ω ∈ gone roll n v (k + 1) ∧
    ∀ j ≤ k, ∀ w : SumValue, ω ∉ gone roll n w j}

theorem mem_firstHitEvent {Ω : Type u} {roll : ℕ → Ω → Space} {n : ℕ} {v : SumValue} {ω : Ω} :
    ω ∈ firstHitEvent roll n v ↔
      ∃ k < raceHorizon n, ω ∈ gone roll n v (k + 1) ∧
        ∀ j ≤ k, ∀ w : SumValue, ω ∉ gone roll n w j := Iff.rfl

/-- First passage for `v`, with an out-of-range sentinel if `v` fails to reach `n` by the horizon. -/
noncomputable def hitTime {Ω : Type u} (roll : ℕ → Ω → Space) (n : ℕ) (v : SumValue) (ω : Ω) : ℕ :=
  if h : ∃ k ≤ raceHorizon n, n ≤ visits roll v k ω then Nat.find h else raceHorizon n + 1

theorem hitTime_le {Ω : Type u} (roll : ℕ → Ω → Space) (n : ℕ) (v : SumValue) (ω : Ω) :
    hitTime roll n v ω ≤ raceHorizon n + 1 := by sorry

theorem exists_wins_iff_exists_min_hitTime {Ω : Type u} (roll : ℕ → Ω → Space)
    (n : ℕ) (ω : Ω) (hn : 0 < n) (v : SumValue) :
    ω ∈ firstHitEvent roll n v ↔
      hitTime roll n v ω ≤ raceHorizon n ∧
        ∀ w : SumValue, hitTime roll n v ω ≤ hitTime roll n w ω := by sorry

theorem not_exists_firstHitEvent_of_none {Ω : Type u} (roll : ℕ → Ω → Space) {n : ℕ}
    (ω : Ω) (h : ∀ k ≤ raceHorizon n, ∀ w : SumValue, ω ∉ gone roll n w k) :
    ∀ v : SumValue, ω ∉ firstHitEvent roll n v := by sorry

/-- The event that the value `seven` is the first sum value to be recorded `n` times. -/
def winsSeven {Ω : Type u} (roll : ℕ → Ω → Space) (n : ℕ) : Set Ω := firstHitEvent roll n seven

/-- `α_n`, the real probability that `7` does not win the repeated two-dice game with stopping
parameter `n`: the complement of the first-hit event `Dice.winsSeven roll n`. -/
def alpha {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (roll : ℕ → Ω → Space) (n : ℕ) : ℝ :=
  (μ (winsSeven roll n)ᶜ).toReal

/-- The complement of the event that `7` wins is the event that some sum value other than `7` is
the first value to reach multiplicity `n`. -/
theorem alpha_eq_other_wins {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (roll : ℕ → Ω → Space) (n : ℕ) (hn : 0 < n) :
    alpha μ roll n = (μ {ω | ∃ w : SumValue, w ≠ seven ∧ ω ∈ firstHitEvent roll n w}).toReal :=
  sorry

/-- At positive target multiplicity, every outcome stream has a unique winning sum. -/
theorem existsUnique_firstHitEvent {Ω : Type u} (roll : ℕ → Ω → Space) (n : ℕ) (ω : Ω) :
    ∃! v : SumValue, ω ∈ firstHitEvent roll (n + 1) v := by sorry

/-- The failure probability under the actual independent stream of rolls with one-roll law `π`. -/
noncomputable def raceFailure (π : PMF Space) (v : SumValue) (n : ℕ) : ℝ :=
  ((Measure.infinitePi fun _ : ℕ ↦ π.toMeasure)
    (firstHitEvent (fun k (r : ℕ → Space) ↦ r k) n v)ᶜ).toReal

/-- Independent sums from the given one-roll law give the same race probabilities as the product
space. Every roll must have the specified law. -/
theorem firstHit_law {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {roll : ℕ → Ω → Space} {π : PMF Space}
    (hlaw : ∀ k, @HasLaw Ω Space _ _ (roll k) π.toMeasure μ)
    (hindep : iIndepFun (fun k ω ↦ sumValue (roll k ω)) μ) (v : SumValue) (n : ℕ) :
    (μ (firstHitEvent roll n v)ᶜ).toReal = raceFailure π v n := by sorry

/-- A unique most likely value wins the multiplicity race with probability tending to one. -/
theorem raceFailure_tendsto_of_strictMax (π : PMF Space) (v : SumValue)
    (hmax : ∀ w : SumValue, w ≠ v → (π.map sumValue) w < (π.map sumValue) v) :
    Filter.Tendsto (fun n ↦ raceFailure π v n) Filter.atTop (nhds 0) := by sorry

/-- Every sum value other than `7` has strictly smaller one-round real mass than `7` under the fair
two-dice law: `7` is the most likely sum. -/
theorem sumLaw_seven_most_likely (v : SumValue) (hv : v ≠ seven) :
    (sumLaw v).toReal < (sumLaw seven).toReal := sorry

/-- The one-round mass of `7` in the uniform two-dice measure `Dice.distribution` equals its mass
in the sum law `Dice.sumLaw`. -/
theorem distribution_sumIs_seven_eq_sumLaw :
    (distribution (sumIs 7)).toReal = (sumLaw seven).toReal := sorry

/-- The sum value `7` has strictly positive one-round probability under the uniform two-dice
measure. -/
theorem distribution_seven_pos : 0 < (distribution (sumIs 7)).toReal := sorry

end Dice
