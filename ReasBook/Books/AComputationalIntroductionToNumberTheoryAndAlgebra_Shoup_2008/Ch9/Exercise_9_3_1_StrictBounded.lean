/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Definition_9_2_2_ExecutionPath
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Strictly bounded probabilistic algorithms and the number-theoretic core of Exercise 9.4

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 305.



The source models a probabilistic algorithm `A` on a fixed input `x` by its execution paths
(Definition 9.2.2): a length-`ℓ` execution path is a finite bit string that drives the first `ℓ`
steps of the computation, i.e. an element of `ExecutionPath ℓ = Fin ℓ → Bool`. Example 9.1
says that `A`'s running time on `x` is *strictly bounded* by `ℓ` exactly when every execution path
of length `ℓ` is complete, and that then "one can much more simply model `A`'s computation on `x`
by working with the uniform distribution on execution paths of length `ℓ`". In that model the
output is a function `Y` of the execution path, and the output distribution is the pushforward of
the uniform path measure along `Y`.

This module owns the reusable objects of that model — the uniform path measure `pathMeasure`, the
pushforward `outputLaw`, the predicate `HasUniformOutput` that the output distribution is uniform
on `Fin m`, and the number-theoretic predicate `IsPowerOfTwo` — together with the core theorem
`exists_pow_two_of_hasUniformOutput`: a strictly bounded algorithm with uniform output on
`{0, …, m - 1}` forces `m` to be a power of `2`. The concrete output encodings `bitsToFin` and
the classification `isPowerOfTwo_iff_exists_strictlyBounded_uniform` record the positive direction
of §9.2 ("if `m = 2 ^ k` we can do this directly"). The non-Prop data (`pathMeasure`,
`outputLaw`, `bitsToFin`) is explicit; only the `Prop`-valued uniformity/cardinality laws are
deferred.

The source-facing entries live in the target file `Ch9/Exercise_9_3_1.lean`, which imports this
module.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public section

universe u

namespace ProbabilisticAlgorithm

/-- `m` is a power of `2`: the source's clause "`m` is a power of `2`", i.e. `m = 2 ^ k` for some
`k`. This is the predicate whose failure is the hypothesis of Exercise 9.4. -/
def IsPowerOfTwo (m : ℕ) : Prop :=
  ∃ k, m = 2 ^ k

/-- The negation of `IsPowerOfTwo`: "`m` is not a power of `2`" is the statement that no exponent
`k` produces `m`. This is the hypothesis of Exercise 9.4. -/
theorem not_isPowerOfTwo_iff (m : ℕ) : ¬ IsPowerOfTwo m ↔ ∀ k, m ≠ 2 ^ k := by
  simp [IsPowerOfTwo]

/-- The uniform path measure of a computation whose running time is strictly bounded by `ℓ`:
the uniform distribution on the finitely many execution paths
`ExecutionPath ℓ = Fin ℓ → Bool`. This is the model that Example 9.1 attaches to a strictly
bounded running time. -/
noncomputable def pathMeasure (ℓ : ℕ) : Measure (ExecutionPath ℓ) :=
  (PMF.uniformOfFintype (ExecutionPath ℓ)).toMeasure

/-- The uniform path measure assigns to a single execution path `w` the weight `(2 ^ ℓ)⁻¹`:
there are `2 ^ ℓ` execution paths of length `ℓ`, each equally likely. -/
theorem pathMeasure_singleton (ℓ : ℕ) (w : ExecutionPath ℓ) :
    pathMeasure ℓ {w} = ((2 : ℝ≥0∞) ^ ℓ)⁻¹ := by
  rw [pathMeasure, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton w),
    PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow]
  norm_num

/-- The uniform path measure is a probability measure. -/
theorem isProbabilityMeasure_pathMeasure (ℓ : ℕ) : IsProbabilityMeasure (pathMeasure ℓ) :=
  ⟨by
    rw [pathMeasure, PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.univ]
    exact Set.subset_univ _⟩

/-- The output law of a strictly bounded computation: the distribution of the output `Y` under
the uniform path measure, i.e. the pushforward of `pathMeasure ℓ` along `Y`. This is the source's
"output distribution" of a strictly bounded probabilistic algorithm. -/
noncomputable def outputLaw {ℓ : ℕ} {α : Type u} [MeasurableSpace α]
    (Y : ExecutionPath ℓ → α) : Measure α :=
  (pathMeasure ℓ).map Y

/-- The output of a strictly bounded computation with bound `ℓ` and output in `{0, …, m - 1}` is
uniformly distributed: its output law `outputLaw Y` is the uniform distribution on `Fin m`. This
is the source's "output distribution is uniform on `{0, …, m - 1}`". -/
def HasUniformOutput {ℓ m : ℕ} [NeZero m] (Y : ExecutionPath ℓ → Fin m) : Prop :=
  outputLaw Y = (PMF.uniformOfFintype (Fin m)).toMeasure

/-- Bridge to the per-value form of uniformity: the output law is uniform exactly when every value
`i : Fin m` has equal probability `(m : ℝ≥0∞)⁻¹` under the output law. -/
theorem hasUniformOutput_iff_apply {ℓ m : ℕ} [NeZero m] (Y : ExecutionPath ℓ → Fin m) :
    HasUniformOutput Y ↔ ∀ i : Fin m, outputLaw Y {i} = (m : ℝ≥0∞)⁻¹ := by
  constructor
  · intro h i
    rw [h, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
      PMF.uniformOfFintype_apply, Fintype.card_fin]
  · intro h
    rw [HasUniformOutput]
    refine Measure.ext_of_singleton fun i => ?_
    rw [h i, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i),
      PMF.uniformOfFintype_apply, Fintype.card_fin]

/-- The cardinality form of the output weight: the probability that the output of a strictly
bounded computation equals `i` is the number of execution paths mapping to `i`, divided by the
total number `2 ^ ℓ` of execution paths. -/
theorem outputLaw_singleton_eq_card_fiber {ℓ m : ℕ} [NeZero m]
    (Y : ExecutionPath ℓ → Fin m) (i : Fin m) :
    outputLaw Y {i} =
      ((Finset.univ.filter fun w => Y w = i).card : ℝ≥0∞) / (2 : ℝ≥0∞) ^ ℓ :=
  sorry

/-- Core number-theoretic content of Exercise 9.4: a strictly bounded probabilistic algorithm
with output in `{0, …, m - 1}` whose output distribution is uniform forces `m` to be a power of
`2`, `m = 2 ^ k` for some `k ≤ ℓ`. This is the contrapositive of the source's impossibility
claim. -/
theorem exists_pow_two_of_hasUniformOutput {ℓ m : ℕ} [NeZero m]
    {Y : ExecutionPath ℓ → Fin m} (h : HasUniformOutput Y) :
    ∃ k ≤ ℓ, m = 2 ^ k := sorry

/-- If `m` is not a power of `2`, no strictly bounded probabilistic algorithm has output
uniformly distributed on `{0, …, m - 1}`. This is the source's impossibility statement in
contradiction form: a bound `ℓ`, an output `Y : ExecutionPath ℓ → Fin m`, and uniform output
are mutually inconsistent when `m` is not a power of `2`. -/
theorem false_of_not_isPowerOfTwo_of_hasUniformOutput {ℓ m : ℕ} [NeZero m]
    {Y : ExecutionPath ℓ → Fin m} (hnot : ¬ IsPowerOfTwo m) (h : HasUniformOutput Y) :
    False := by
  obtain ⟨k, -, hk⟩ := exists_pow_two_of_hasUniformOutput h
  exact hnot ⟨k, hk⟩

/-- Direct reading of the source's §9.2 construction for powers of `2`: interpreting the `k` bits
of a length-`k` execution path as the binary expansion `∑ i, b i * 2 ^ i` yields an output in
`{0, …, 2 ^ k - 1}`. The value is explicit noncomputable data; the range bound is a `Prop`
obligation. -/
noncomputable def bitsToFin (k : ℕ) (w : ExecutionPath k) : Fin (2 ^ k) :=
  ⟨∑ i : Fin k, (if w i then 1 else 0) * 2 ^ (i : ℕ), by
    have h : ∀ i : Fin k, (if w i then 1 else 0) * 2 ^ (i : ℕ) ≤ 2 ^ (i : ℕ) := by
      intro i
      split <;> simp
    have hsum : ∀ n, (∑ i ∈ Finset.range n, 2 ^ i : ℕ) = 2 ^ n - 1 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have : 0 < 2 ^ m := pow_pos (by norm_num) m
          omega
    calc ∑ i : Fin k, (if w i then 1 else 0) * 2 ^ (i : ℕ)
        ≤ ∑ i : Fin k, 2 ^ (i : ℕ) := Finset.sum_le_sum fun i _ => h i
      _ = ∑ i ∈ Finset.range k, 2 ^ i := by rw [Fin.sum_univ_eq_sum_range]
      _ = 2 ^ k - 1 := hsum k
      _ < 2 ^ k := by
          have : 0 < 2 ^ k := pow_pos (by norm_num) k
          omega⟩

/-- The direct construction of §9.2 is uniform: when `m = 2 ^ k`, reading the `k` bits of an
execution path as a binary number gives an output distribution uniform on `{0, …, m - 1}`. -/
theorem bitsToFin_hasUniformOutput (k : ℕ) : HasUniformOutput (bitsToFin k) := sorry

/-- The complete classification behind Exercise 9.4: for `m > 0`, there is a strictly bounded
probabilistic algorithm with output uniformly distributed on `{0, …, m - 1}` if and only if `m`
is a power of `2`. The forward direction is the impossibility claim; the reverse direction is the
direct construction of §9.2. -/
theorem isPowerOfTwo_iff_exists_strictlyBounded_uniform (m : ℕ) [NeZero m] :
    IsPowerOfTwo m ↔ ∃ ℓ, ∃ Y : ExecutionPath ℓ → Fin m, HasUniformOutput Y := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, bitsToFin k, bitsToFin_hasUniformOutput k⟩
  · rintro ⟨ℓ, Y, h⟩
    obtain ⟨k, -, hk⟩ := exists_pow_two_of_hasUniformOutput h
    exact ⟨k, hk⟩

end ProbabilisticAlgorithm

end
