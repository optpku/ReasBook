/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_3_5_UniformSampler
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_3_1_StrictBounded
public import Mathlib.Probability.Distributions.Uniform

/-!
# Remark 9.3.1 — generating a uniform number in `{0, …, m - 1}`

The opening setup sentence of §9.2 ("Generating a random number from a given interval") of the
source fixes the object of this remark: *"Suppose we want to generate a number, uniformly at
random from the interval `{0, …, m - 1}`, for a given positive integer `m`."*

The uniform law on `Fin m` represents the source's positive-length interval. The
point weights and support are given below. Algorithm RN realizes this law.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilisticAlgorithm

/-- Remark 9.3.1, the uniform draw on the interval `{0, …, m - 1}` for a positive integer `m`:
the source's *"generate a number, uniformly at random from the interval `{0, …, m - 1}`, for a
given positive integer `m`"*, realized as mathlib's canonical uniform law
`PMF.uniformOfFintype (Fin m)` on the `m`-element type `Fin m = {0, …, m - 1}` (whose `Fin`
values are exactly the source's `0, …, m - 1`). The value drawn is a `Fin m`, and the
positive-integer hypothesis `[NeZero m]` encodes the source's "given positive integer `m`". -/
noncomputable def uniformDrawOnInterval (m : ℕ) [NeZero m] : PMF (Fin m) :=
  PMF.uniformOfFintype (Fin m)

/-- The value drawn by `uniformDrawOnInterval m` has weight `m⁻¹`: the canonical uniform law gives
every one of the `m` values `0, …, m - 1` the same probability `(Fintype.card (Fin m))⁻¹ = m⁻¹`.
This is the source's "uniformly at random". -/
theorem uniformDrawOnInterval_apply (m : ℕ) [NeZero m] (i : Fin m) :
    uniformDrawOnInterval m i = (m : ℝ≥0∞)⁻¹ := sorry

/-- The support of the draw `uniformDrawOnInterval m` is the whole interval `{0, …, m - 1}`: every
one of the `m` values `Fin m` is attained with nonzero probability, so the support is `Set.univ`. -/
theorem uniformDrawOnInterval_support (m : ℕ) [NeZero m] :
    (uniformDrawOnInterval m).support = Set.univ := sorry

/-- The draw `uniformDrawOnInterval m` has finite support: the source's interval `{0, …, m - 1}`
is a finite set, as the source requires `m` to be a positive integer. -/
theorem uniformDrawOnInterval_support_finite (m : ℕ) [NeZero m] :
    (uniformDrawOnInterval m).support.Finite := sorry

/-- The support of the draw `uniformDrawOnInterval m` is non-empty, as the source requires `m` to
be a positive integer. -/
theorem uniformDrawOnInterval_support_nonempty (m : ℕ) [NeZero m] :
    (uniformDrawOnInterval m).support.Nonempty := sorry

/-- Bridge to the literal integer interval: the values of the draw `uniformDrawOnInterval m` are
the source's `{0, …, m - 1}`. The embedding `fun i ↦ ((i : ℕ) : ℤ)` maps the carrier `Fin m`
bijectively onto the integer interval `Set.Ico (0 : ℤ) m = {0, …, m - 1}`. -/
theorem uniformDrawOnInterval_values_eq_Ico (m : ℕ) :
    (Set.univ : Set (Fin m)).image (fun i : Fin m ↦ ((i : ℕ) : ℤ)) =
      Set.Ico (0 : ℤ) (m : ℤ) := sorry

end ProbabilisticAlgorithm

end
