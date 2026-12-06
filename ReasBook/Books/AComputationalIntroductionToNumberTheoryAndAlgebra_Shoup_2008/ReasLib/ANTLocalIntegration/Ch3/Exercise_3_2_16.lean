/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Order.Monotone.Basic

/-!
# Exercise 3.2.16 (printed Exercise 3.16)

On even inputs the first exponent is the square of the next odd integer and the second
is the square of the input. On odd inputs the second exponent is the square of the next even
integer and the first is the square of the input. Both functions are nondecreasing.
-/

open Asymptotics Filter

public section

def exercise_3_2_16_f (n : ℕ) : ℕ := 2 ^ ((2 * (n / 2) + 1) ^ 2)

/-- Exercise 3.2.16, concrete witness `g` (phase `1` of the oscillating-halving exponential): the
map `n ↦ 2 ^ ((2 * ((n + 1) / 2)) ^ 2)` on `ℕ`, which is `2 ^ n` for odd `n` and `2 ^ (n - 1)` for positive
even `n`. It is non-decreasing (`exercise_3_2_16_g_monotone`), strictly positive
(`exercise_3_2_16_g_pos`), and dominates the other phase along the even indices, giving
`¬ g =O[atTop] f` (`not_isBigO_exercise_3_2_16_g_f`). -/
def exercise_3_2_16_g (n : ℕ) : ℕ := 2 ^ ((2 * ((n + 1) / 2)) ^ 2)

/-- Exercise 3.2.16: the witness `exercise_3_2_16_f` is non-decreasing, matching the source's
requirement that `f` be a non-decreasing function. -/
theorem exercise_3_2_16_f_monotone : Monotone exercise_3_2_16_f :=
  sorry

/-- Exercise 3.2.16: the witness `exercise_3_2_16_g` is non-decreasing, matching the source's
requirement that `g` be a non-decreasing function. -/
theorem exercise_3_2_16_g_monotone : Monotone exercise_3_2_16_g :=
  sorry

/-- Exercise 3.2.16: the witness `exercise_3_2_16_f` takes strictly positive values, matching the
source's requirement that `f` map positive integers to positive integers. -/
theorem exercise_3_2_16_f_pos : ∀ n, 0 < exercise_3_2_16_f n :=
  sorry

/-- Exercise 3.2.16: the witness `exercise_3_2_16_g` takes strictly positive values, matching the
source's requirement that `g` map positive integers to positive integers. -/
theorem exercise_3_2_16_g_pos : ∀ n, 0 < exercise_3_2_16_g n :=
  sorry

/-- Exercise 3.2.16 (1): with `f` and `g` the two phases of the oscillating-halving exponential,
`f ≠ O(g)`: reading the chapter's `O` as `Asymptotics.IsBigO` along `atTop` on the ℝ-coercion of the
`ℕ`-valued witnesses, `(fun n ↦ (exercise_3_2_16_f n : ℝ))` is not `=O[atTop]`
`(fun n ↦ (exercise_3_2_16_g n : ℝ))`. -/
theorem not_isBigO_exercise_3_2_16_f_g :
    ¬ (fun n ↦ (exercise_3_2_16_f n : ℝ)) =O[atTop] fun n ↦ (exercise_3_2_16_g n : ℝ) :=
  sorry

/-- Exercise 3.2.16 (2): with `f` and `g` the two phases of the oscillating-halving exponential,
`g ≠ O(f)`: reading the chapter's `O` as `Asymptotics.IsBigO` along `atTop` on the ℝ-coercion of the
`ℕ`-valued witnesses, `(fun n ↦ (exercise_3_2_16_g n : ℝ))` is not `=O[atTop]`
`(fun n ↦ (exercise_3_2_16_f n : ℝ))`. -/
theorem not_isBigO_exercise_3_2_16_g_f :
    ¬ (fun n ↦ (exercise_3_2_16_g n : ℝ)) =O[atTop] fun n ↦ (exercise_3_2_16_f n : ℝ) :=
  sorry

/-- Exercise 3.2.16: the source's literal "give an example" reading — there exist two non-decreasing
`ℕ`-valued functions with strictly positive values (each mapping positive integers to positive
integers) such that neither is `O` of the other, read as `Asymptotics.IsBigO` along `atTop` on their
ℝ-coercions. This existence bundle is witnessed by the concrete definitions `exercise_3_2_16_f` and
`exercise_3_2_16_g` together with their companion lemmas rather than by an unstructured choice. -/
theorem exists_monotone_pair_not_isBigO_3_2_16 :
    ∃ f g : ℕ → ℕ, Monotone f ∧ Monotone g ∧ (∀ n, 0 < f n) ∧ (∀ n, 0 < g n) ∧
      ¬ (fun n ↦ (f n : ℝ)) =O[atTop] (fun n ↦ (g n : ℝ)) ∧
      ¬ (fun n ↦ (g n : ℝ)) =O[atTop] (fun n ↦ (f n : ℝ)) :=
  sorry

end

-- Exercise 3.2.16: the canonical owners reused by the statements above, recorded as anchors. The
-- chapter's `O` is `Asymptotics.IsBigO` at `atTop` on the ℝ-coercion of the `ℕ`-valued witnesses;
-- the oscillation tool converting `=o` into a non-`O` clause is `Asymptotics.IsLittleO.not_isBigO`;
-- the exponential comparison for the proof stage is `Asymptotics.isLittleO_pow_pow_atTop_of_lt`;
-- and the source's "non-decreasing" is `Monotone`.
#check Asymptotics.IsBigO
#check Asymptotics.IsLittleO.not_isBigO
#check Asymptotics.isLittleO_pow_pow_atTop_of_lt
#check Monotone
