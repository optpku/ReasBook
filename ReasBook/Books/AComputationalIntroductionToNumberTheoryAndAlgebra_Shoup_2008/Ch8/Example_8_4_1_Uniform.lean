/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The uniform law on `{1, …, m}` and its value map

The reusable data behind the computation of the mean and variance of a random variable `X` that
is uniformly distributed over `{1, …, m}`. The values `{1, …, m}` are indexed by `Fin m`, with
`FinUniform.value m k = (k : ℝ) + 1`, and the uniform law is the canonical finite uniform law
`PMF.uniformOfFintype (Fin m)`. Nonemptiness of `Fin m` is supplied explicitly from the source
hypothesis `1 ≤ m`, never through an ambient instance.
-/

open MeasureTheory

@[expose] public section

namespace FinUniform

/-- The source range `{1, …, m}` is nonempty when `1 ≤ m`, which also makes the index set
`Fin m` nonempty. -/
theorem nonempty_of_one_le (m : ℕ) (hm : 1 ≤ m) : Nonempty (Fin m) :=
  ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩⟩

/-- The uniform distribution over `{1, …, m}`, realized on the index set `Fin m`: the canonical
finite uniform law `PMF.uniformOfFintype (Fin m)`. The nonemptiness of `Fin m` is an explicit
parameter, supplied from the source hypothesis `1 ≤ m` through `nonempty_of_one_le`. -/
noncomputable def distribution (m : ℕ) (ne : Nonempty (Fin m)) : PMF (Fin m) :=
  PMF.uniformOfFintype (Fin m)

/-- The random variable uniformly distributed over `{1, …, m}`: the index `k : Fin m` carries
the value `(k : ℝ) + 1`. -/
def value (m : ℕ) : Fin m → ℝ := fun k ↦ (k : ℝ) + 1

/-- The value set `{1, …, m}` has at least two distinct points once `m ≠ 1`: `Fin m` is then not
a subsingleton, so the uniform variable `X` is not constant. -/
theorem not_subsingleton {m : ℕ} (hm : m ≠ 1) : ¬ Subsingleton (Fin m) := sorry

/-- The uniform law on `{1, …, m}` is a probability measure. -/
instance isProbabilityMeasure_distribution (m : ℕ) (ne : Nonempty (Fin m)) :
    IsProbabilityMeasure (distribution m ne).toMeasure :=
  PMF.toMeasure.isProbabilityMeasure (distribution m ne)

end FinUniform
