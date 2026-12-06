/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# `Definition 8.2.3`: independent events and the conditional-probability form

Events `A` and `B` are *independent* when `P[A ∩ B] = P[A] · P[B]`. This notion is mathlib's
canonical `ProbabilityTheory.IndepSet A B μ`, whose specification theorem
`indepSet_iff_measure_inter_eq_mul` is exactly the defining factorization. The genuinely new
content of the item is the characteristic: if `P[B] ≠ 0`, then `A` and `B` are independent
exactly when `P[A | B] = P[A]`; this is the labeled bridge theorem below.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω}

/-- `Definition 8.2.3`. Characterization of independence by conditional probability: for events
`A`, `B` of a probability measure `μ` with `μ B ≠ 0`, one has
`IndepSet A B μ ↔ μ[A | B] = μ A`. In words, conditioning on the occurrence of `B` does not
change the likelihood of `A`. -/
theorem indepSet_iff_cond_eq [IsProbabilityMeasure μ] (hA : MeasurableSet A)
    (hB_meas : MeasurableSet B) (hB : μ B ≠ 0) :
    IndepSet A B μ ↔ μ[A | B] = μ A :=
  sorry

end ProbabilityTheory

/- Definition 8.2.3 (definition clause and conditional form): the defining equation
`P[A ∩ B] = P[A] · P[B]` is exactly mathlib's specification of `IndepSet`, and `μ[A | B]` is the
conditional probability `cond μ B`. The conditional form is stated for a probability measure
`[IsProbabilityMeasure μ]`, which supplies the `IsZeroOrProbabilityMeasure` instance needed by
`indepSet_iff_measure_inter_eq_mul`. -/
#check @ProbabilityTheory.IndepSet
#check @ProbabilityTheory.indepSet_iff_measure_inter_eq_mul
#check @ProbabilityTheory.IndepSet.measure_inter_eq_mul
#check @ProbabilityTheory.cond
#check @ProbabilityTheory.cond_apply
#check @ProbabilityTheory.cond_mul_eq_inter
