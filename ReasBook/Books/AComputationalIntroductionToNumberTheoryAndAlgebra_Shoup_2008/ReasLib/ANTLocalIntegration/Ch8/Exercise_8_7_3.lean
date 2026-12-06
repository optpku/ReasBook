/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_3_Fibers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_1_MeanAbsBound
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exercise 8.7.3 (book Exercise 8.49)

Let `{Φ r}_{r ∈ R}` be an ε-almost universal family of hash functions from `S` to `T`, and let
`H` be a random variable uniformly distributed over `R`. Let `I ⊆ S` be a subset of size `n > 0`.
Let `C` be the event that `Φ (H ω) i = Φ (H ω) j` for some `i, j ∈ I` with `i ≠ j`. The random
variables are the target counts `N t = #{i ∈ I : Φ (H ω) i = t}`, the maximum occupancy
`M = max {N t : t ∈ T}`, and the load `L s = #{i ∈ I : Φ (H ω) s = Φ (H ω) i}` for `s ∈ S`.

The source proves `P[C] ≤ ε n (n - 1) / 2`, `E[M] ≤ Real.sqrt (ε n² + n)`, and, for each
`s ∈ S`, `E[L s] ≤ 1 + ε n`. The objects `C`, `M` and `L s` are the concrete data owners
`HashSetup.collision`, `HashSetup.maxCount` and `HashSetup.load`, with `HashSetup.fiber` giving
the counts `N t` indexed by a representative of each target value.
-/

open MeasureTheory

public section

universe uR uS uT uΩ

namespace HashFamily

variable {R : Type uR} {S : Type uS} {T : Type uT} {Ω : Type uΩ}
  [Fintype R] [Fintype S] [Fintype T] [DecidableEq T] [MeasurableSpace Ω] [MeasurableSpace R] [MeasurableSingletonClass R]

/-- Exercise 8.7.3 (a), book Exercise 8.49: for an ε-almost universal family `Φ`, a key `H`
uniform over `R`, and `I ⊆ S` of size `n > 0`, the collision event `C` satisfies
`P[C] ≤ ε n (n - 1) / 2`. -/
theorem Exercise_8_7_3_collisionProbability_le (B : HashSetup R S T Ω) (I : Finset S) (n : ℕ)
    (hn : I.card = n) (hnpos : 0 < n) (hε : 0 ≤ B.ε) (hColl : MeasurableSet (B.collision I)) :
    B.P.real (B.collision I) ≤ (B.ε : ℝ) * n * (n - 1) / 2 := sorry

/-- Exercise 8.7.3 (b), book Exercise 8.49: the maximum occupancy `M = max {N t : t ∈ T}`
satisfies `E[M] ≤ Real.sqrt (ε n² + n)` for `I ⊆ S` of size `n`, under the measurability and
integrability of `M` on the probability space. -/
theorem Exercise_8_7_3_maxCount_expectation_le (B : HashSetup R S T Ω) (I : Finset S) (n : ℕ)
    (hn : I.card = n) (hnpos : 0 < n) (hε : 0 ≤ B.ε) (hIntMeas : Measurable (fun ω ↦ (B.maxCount I ω : ℝ)))
    (hInt : Integrable (fun ω ↦ (B.maxCount I ω : ℝ)) B.P) :
    (∫ ω, (B.maxCount I ω : ℝ) ∂B.P) ≤ Real.sqrt ((B.ε : ℝ) * n ^ 2 + n) := sorry

/-- Exercise 8.7.3 (c), book Exercise 8.49: for each `s ∈ S`, the load
`L s = #{i ∈ I : Φ (H ω) s = Φ (H ω) i}` satisfies `E[L s] ≤ 1 + ε n` for `I ⊆ S` of size `n`,
under the measurability and integrability of `L s` on the probability space. -/
theorem Exercise_8_7_3_load_expectation_le (B : HashSetup R S T Ω) (I : Finset S) (n : ℕ)
    (hn : I.card = n) (hnpos : 0 < n) (hε : 0 ≤ B.ε) (s : S) (hLoadMeas : Measurable (fun ω ↦ (B.load I s ω : ℝ)))
    (hLoadInt : Integrable (fun ω ↦ (B.load I s ω : ℝ)) B.P) :
    (∫ ω, (B.load I s ω : ℝ) ∂B.P) ≤ 1 + (B.ε : ℝ) * n := sorry

end HashFamily
