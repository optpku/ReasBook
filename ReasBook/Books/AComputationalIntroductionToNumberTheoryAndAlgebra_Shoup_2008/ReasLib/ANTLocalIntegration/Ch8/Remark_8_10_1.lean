/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_10_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_11_1
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.PNat.Equiv

/-!
# Remark 8.10.1: distributions over infinite sample spaces

In addition to working with probability distributions over finite sample spaces, one can also work
with distributions over infinite sample spaces. In this text those infinite sample spaces are the
countably infinite ones, in bijection `f : ℕ+ ≃ Ω` with the positive integers and enumerated as
`ω_i := f(i)`. A distribution on `Ω` is a mass function `p : PMF Ω` with total mass one, and the
enumerated total `∑' i : ℕ+, p (f i)` equals one for every bijection `f` and therefore does not
depend on the chosen enumeration.
-/

universe u

public section

open scoped ENNReal

namespace ProbabilityTheory.PMF

/-- Remark 8.10.1. Besides distributions over finite sample spaces, one can work with
distributions over countably infinite sample spaces: for `p : PMF Ω` on a countably infinite
`Ω`, `p` is a discrete distribution (`IsDiscrete p`). -/
theorem isDiscrete_of_countablyInfiniteSampleSpace {Ω : Type u} (p : PMF Ω)
    (h : Ch8.Definition_8_11_1.CountablyInfinite Ω) : IsDiscrete p :=
  isDiscrete_of_countablyInfinite p h

/-- Remark 8.10.1. The countably infinite sample space `Ω` admits an enumeration, i.e. a
bijection `f : ℕ+ ≃ Ω` with `ω_i := f(i)`. -/
theorem exists_enumeration_of_countablyInfinite {Ω : Type u}
    (h : Ch8.Definition_8_11_1.CountablyInfinite Ω) : Nonempty (ℕ+ ≃ Ω) :=
  Ch8.Definition_8_11_1.countablyInfinite_iff Ω |>.mp h

/-- For a distribution `p : PMF Ω` and any bijection `f : ℕ+ ≃ Ω` giving the enumeration
`ω_i := f(i)`, the masses sum to one, `∑' i : ℕ+, p (ω_i) = 1`. -/
theorem tsum_enum_eq_one {Ω : Type u} (p : PMF Ω) (f : ℕ+ ≃ Ω) :
    (∑' i : ℕ+, p (f i)) = 1 :=
  sorry

/-- For a distribution `p : PMF Ω` and two bijections `f, g : ℕ+ ≃ Ω` giving the enumerations
`ω_i := f(i)` and `ϖ_i := g(i)`, the enumerated total mass does not depend on the enumeration,
`∑' i : ℕ+, p (f i) = ∑' i : ℕ+, p (g i)`. -/
theorem tsum_enum_independent {Ω : Type u} (p : PMF Ω) (f g : ℕ+ ≃ Ω) :
    (∑' i : ℕ+, p (f i)) = ∑' i : ℕ+, p (g i) :=
  sorry

end ProbabilityTheory.PMF

end

/- Reuse block: Mathlib and the project already own the individual ingredients; a distribution is
`PMF Ω` with total mass one (`PMF.tsum_coe`), reindexing along an equivalence is `Equiv.tsum_eq`,
countably infinite sample spaces are `Ch8.Definition_8_11_1.CountablyInfinite` with
`countablyInfinite_iff`, and discreteness is `ProbabilityTheory.PMF.IsDiscrete`. -/
#check @PMF
#check @PMF.tsum_coe
#check @Equiv.tsum_eq
#check @ProbabilityTheory.PMF.IsDiscrete
#check @ProbabilityTheory.PMF.isDiscrete_iff_finite_or_countablyInfinite
#check @Ch8.Definition_8_11_1.CountablyInfinite
#check @Ch8.Definition_8_11_1.countablyInfinite_iff
#check @ProbabilityTheory.PMF.isDiscrete_of_countablyInfinite
