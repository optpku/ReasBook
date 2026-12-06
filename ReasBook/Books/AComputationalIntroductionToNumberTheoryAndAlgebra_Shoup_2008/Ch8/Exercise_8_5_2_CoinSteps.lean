/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_Walk

/-!
# The fair-coin simple random walk

Concrete primitives for the fair-coin walk of §8.5: the sign `1` or `-1` attached to a sequence of
coin tosses, the `ℕ`-indexed step family read off from `n` tosses, the joint product law
`Measure.pi (fun _ : Fin n ↦ uniformOn {true, false})`, and the independence and marginal-law
facts that the product law carries.
-/

open MeasureTheory ProbabilityTheory

universe u

@[expose] public section

namespace Ch8

/-- The sign step `if ω i then 1 else -1` at coordinate `i` of a `Bool`-valued sequence: the walk
moves one unit right on `true` and one unit left on `false`. -/
noncomputable def bitSign {n : ℕ} (ω : Fin n → Bool) (i : Fin n) : ℝ :=
  if ω i then 1 else -1

/-- The fair-coin step variables `Y i ω = if ω i then 1 else -1`, where `ω : Fin n → Bool` is a
sample of the `n` coin tosses. -/
noncomputable def fairCoinSteps (n : ℕ) : Fin n → (Fin n → Bool) → ℝ :=
  fun i ω ↦ bitSign ω i

/-- Embedding of a finite `Fin n`-indexed step family into a `ℕ`-indexed step family by reading off
the first `n` coordinates and `0` elsewhere. -/
noncomputable def finitePrefixFamily {n : ℕ} {Ω : Type u} (Y : Fin n → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun k ω ↦ if h : k < n then Y ⟨k, h⟩ ω else 0

/-- The finite fair-coin step family, as a `ℕ`-indexed family of signs on the first `n`
coordinates: `fairCoinSignSteps n k ω = bitSign ω k` for `k < n` and `0` otherwise. -/
noncomputable def fairCoinSignSteps (n : ℕ) : ℕ → (Fin n → Bool) → ℝ :=
  finitePrefixFamily (fun i ω ↦ bitSign ω i)

/-- The product law of `n` fair coin tosses, `Measure.pi (fun _ : Fin n ↦ uniformOn {true, false})`
on the sample space `Fin n → Bool`. The source's expectation is taken under this specific joint law
of the whole step tuple. -/
noncomputable def fairCoinJointLaw (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦ uniformOn ({true, false} : Set Bool))

/-- Under the joint product law `fairCoinJointLaw n` of the whole step tuple, the signs
`Y i ω = if ω i then 1 else -1`, embedded as the first `n` terms of a `ℕ`-indexed family, form a
mutually independent family. -/
theorem iIndepFun_fairCoinSignSteps {n : ℕ}
    (h : IsProbabilityMeasure (fairCoinJointLaw n)) :
    iIndepFun (fairCoinSignSteps n) (fairCoinJointLaw n) := sorry

/-- Each step of the fair-coin walk is uniformly distributed over `{-1, 1}`: under the joint
product law `fairCoinJointLaw n`, the law of `ω ↦ bitSign ω i` is `uniformOn {-1, 1}`. -/
theorem hasLaw_bitSign_fairCoinJointLaw {n : ℕ}
    (h : IsProbabilityMeasure (fairCoinJointLaw n)) (i : Fin n) :
    HasLaw (fun ω : Fin n → Bool ↦ bitSign ω i) (uniformOn ({-1, 1} : Set ℝ))
      (fairCoinJointLaw n) := sorry

/-- Realizing a `Fin n`-indexed step family `Y` through `finitePrefixFamily Y` does not change the
position after `n` steps: `walkSum (finitePrefixFamily Y) n = fun ω ↦ ∑ i, Y i ω`. -/
theorem walkSum_finitePrefixFamily {n : ℕ} {Ω : Type u} (Y : Fin n → Ω → ℝ) :
    walkSum (finitePrefixFamily Y) n = fun ω ↦ ∑ i : Fin n, Y i ω := sorry

/-- The position of the fair-coin walk after `n` steps is the sum of the `n` sign steps,
`walkSum (fairCoinSignSteps n) n ω = ∑ i : Fin n, bitSign ω i`. -/
theorem walkSum_fairCoinSignSteps {n : ℕ} (ω : Fin n → Bool) :
    walkSum (fairCoinSignSteps n) n ω = ∑ i : Fin n, bitSign ω i := sorry

/-- The fair-coin steps are measurable in the sample point, so that the position after any number of
steps is measurable. -/
theorem measurable_fairCoinSignSteps {n : ℕ} (k : ℕ) :
    Measurable (fairCoinSignSteps n k) := sorry

end Ch8

end
