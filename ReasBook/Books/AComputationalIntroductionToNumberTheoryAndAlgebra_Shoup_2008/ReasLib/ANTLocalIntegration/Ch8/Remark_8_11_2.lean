/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_11_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_11_2_Mass
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_11_2_Measure

/-!
# Remark 8.11.2: probability of an arbitrary event

The source extends the finite event probability to an arbitrary subset `A` of a discrete sample
space `Ω`: `p[A]` is the sum of the probabilities of the elements of `A`, an infinite series when
`A` is infinite, which converges and does not depend on the enumeration. The owner and its
structural API live in `Ch8.Remark_8_11_2_Mass`, and the measure-theoretic reading in
`Ch8.Remark_8_11_2_Measure`. This file holds the labeled Remark 8.11.2 series reading and the
enumeration `ω_1, ω_2, ...` of Definition 8.11.1 as an explicit series, together with the concrete
finite and indexed-event readings.
-/

public section

universe u v

open scoped ENNReal BigOperators

namespace Ch8

/-- Remark 8.11.2. As in the finite case, an event is an arbitrary subset `A` of the sample space
`Ω` of a discrete probability distribution `p`. Its probability is the sum of the probabilities of
the elements of `A`, an infinite series when `A` is infinite:
`eventProbability p A = ∑' ω, A.indicator p ω`. This series converges
(`eventProbability p A ≠ ∞`), its value does not depend on the particular enumeration of the
elements of `A` (`eventProbability_eq_tsum_comp`), and it lies in `[0, 1]`
(`eventProbability_le_one`, imported from `Ch8.Remark_8_11_2_Measure`). The concrete finite-event
reading is `eventProbability_finite_sum`. -/
theorem eventProbability_eq_sum_of_probabilities {Ω : Type u} (p : PMF Ω) (A : Set Ω) :
    eventProbability p A = ∑' ω, A.indicator p ω := sorry

/-- For any enumeration `f` of the sample space as a sequence `ω_1, ω_2, ...`, the probability of
an event `A` is the series `∑' i, A.indicator p (f i)` over the enumerated elements, so it does not
depend on the particular enumeration `f : ℕ+ ≃ Ω`. -/
theorem eventProbability_eq_tsum_enum {Ω : Type u} (p : PMF Ω) (A : Set Ω) (f : ℕ+ ≃ Ω) :
    eventProbability p A = ∑' i : ℕ+, A.indicator p (f i) := sorry

/-- The same enumeration reading through the canonical enumeration `ω_i = enum Ω i` of
Definition 8.11.1, restricted to a countably infinite sample space `[Denumerable Ω]`:
`eventProbability p A = ∑' i : ℕ+, A.indicator p (enum Ω i)`. -/
theorem eventProbability_eq_tsum_denumerableEnum {Ω : Type u} [Denumerable Ω] (p : PMF Ω)
    (A : Set Ω) : eventProbability p A = ∑' i : ℕ+, A.indicator p (Definition_8_11_1.enum Ω i) :=
  sorry

/-- For a finite event `s`, the probability is the finite sum `∑ ω ∈ s, p ω`, matching the finite
case of Definition 8.1.1. -/
theorem eventProbability_finset_eq_sum {Ω : Type u} (p : PMF Ω) (s : Finset Ω) :
    eventProbability p (s : Set Ω) = ∑ ω ∈ s, p ω := sorry

end Ch8

end
