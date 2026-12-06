/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fintype.Prod

/-!
# The two-dice experiment

The sample-space owner of the two-dice experiment of Example 8.1.6: the product type
`Dice.Space := Fin 6 × Fin 6` modelling `Ω = {1, …, 6} × {1, …, 6}`, its uniform
distribution `Dice.distribution := uniformOn Set.univ`, and the source events `Dice.firstDie`,
`Dice.secondDie` (first/second die is `k`) and `Dice.appearsOnEither` (`k` appears on either
die). The probability computations of the example itself live in the source-facing target,
which imports this module; later Chapter 8 items that reuse the same two-dice setup may import
it directly.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace Dice

/-- The sample space `Ω = {1, …, 6} × {1, …, 6}` of the two-dice experiment: a pair `(s, t)`
with `s` the value of the first die and `t` the value of the second. -/
abbrev Space : Type := Fin 6 × Fin 6

/-- The uniform distribution on the two-dice sample space `Ω`: `P = uniformOn Set.univ`. -/
noncomputable def distribution : Measure Space := uniformOn (Set.univ : Set Space)

/-- The uniform distribution on `Ω` is a probability measure. -/
instance isProbabilityMeasure_distribution : IsProbabilityMeasure distribution :=
  instIsProbabilityMeasure_uniformOn_univ

/-- The event `𝒜_k` that the first die is `k`. -/
def firstDie (k : Fin 6) : Set Space := {p | p.1 = k}

/-- The event `ℬ_k` that the second die is `k`. -/
def secondDie (k : Fin 6) : Set Space := {p | p.2 = k}

/-- The event `𝒞_k = 𝒜_k ∪ ℬ_k` that `k` appears on either of the two dice. -/
def appearsOnEither (k : Fin 6) : Set Space := firstDie k ∪ secondDie k

/-- Membership in the event that the first die is `k`. -/
@[simp] theorem mem_firstDie {k : Fin 6} {p : Space} : p ∈ firstDie k ↔ p.1 = k := Iff.rfl

/-- Membership in the event that the second die is `k`. -/
@[simp] theorem mem_secondDie {k : Fin 6} {p : Space} : p ∈ secondDie k ↔ p.2 = k := Iff.rfl

/-- Membership in the event that `k` appears on either die. -/
@[simp] theorem mem_appearsOnEither {k : Fin 6} {p : Space} :
    p ∈ appearsOnEither k ↔ p.1 = k ∨ p.2 = k := Iff.rfl

/-- The uniform distribution evaluated on an event `s` is the ratio `#s / #Ω` of the cardinality
of the event to the cardinality `#Ω = 36` of the sample space. -/
theorem prob_eq_card_div (s : Set Space) (hs : s.Finite) :
    distribution s = s.ncard / 36 := sorry

end Dice
